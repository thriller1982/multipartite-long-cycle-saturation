[CmdletBinding()]
param(
  [switch]$Clean,
  [string]$BuildRoot = (Join-Path $PSScriptRoot '.verify'),
  [string]$Python = 'python'
)
$ErrorActionPreference='Stop'
Set-Location -LiteralPath $PSScriptRoot
if (!$Clean) { throw 'Use -Clean; there is no incremental acceptance mode.' }
if (Get-Process -Name lean -ErrorAction SilentlyContinue) { throw 'Another Lean worker is running.' }
if (Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.olean') { throw 'Unexpected existing Lean outputs next to source.' }
$version=& lean --version
if ($LASTEXITCODE -or $version -notmatch 'version 4\.14\.0,') { throw "Expected Lean 4.14.0; got $version" }
$BuildRoot=[IO.Path]::GetFullPath($BuildRoot)
New-Item -ItemType Directory -Force -Path $BuildRoot | Out-Null
$mutex=[IO.File]::Open((Join-Path $BuildRoot 'build.lock'), 'OpenOrCreate', 'ReadWrite', 'None')
$before=$env:LEAN_PATH
try {
  $cache=Join-Path $BuildRoot ([guid]::NewGuid().ToString('N'))
  New-Item -ItemType Directory -Path $cache | Out-Null
  $env:LEAN_PATH=$cache
  $log=Join-Path $cache 'audit.txt'
  @($version,'Fresh output; LEAN_PATH contains only this empty output and Lean toolchain Init; --trust=0 -j1 -M256.') |
    Set-Content -LiteralPath $log -Encoding utf8
  $script:seen=[System.Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
  $script:open=[System.Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
  $script:need=[System.Collections.Generic.List[string]]::new()
  function Visit([string]$m) {
    if ($m -ceq 'Init' -or $script:seen.Contains($m)) { return }
    if ($m -cnotmatch '^[A-Za-z][A-Za-z0-9_]*$') { throw "Unsupported import: $m" }
    if (!$script:open.Add($m)) { throw "Cyclic imports at $m" }
    $f=$m+'.lean'
    if (!(Test-Path -LiteralPath $f -PathType Leaf)) { throw "Import not in Init or shipped sources: $m" }
    $src=Get-Content -Raw -LiteralPath $f
    if ($src -cmatch '\b(sorry|admit|axiom|native_decide|unsafe|partial|sorryAx)\b') { throw "Forbidden token in $f" }
    foreach ($im in [regex]::Matches($src,'(?m)^[ \t]*import[ \t]+([A-Za-z0-9_. \t]+)')) {
      foreach ($dep in ($im.Groups[1].Value.Trim() -split '\s+')) { Visit $dep }
    }
    if ($src -cmatch '(?m)^[ \t]*prelude\b') { throw "Unexpected prelude in $f" }
    $script:need.Add($m)
    $null=$script:open.Remove($m)
    $null=$script:seen.Add($m)
  }
  Visit 'Audit'
  if (@(Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.lean').Count -ne $script:need.Count) {
    throw 'Released Lean sources must be exactly the dependency closure of Audit.'
  }
  $count=0; $audited=0; $warnings=0; $i=0
  foreach ($m in $script:need) {
    $src=$m+'.lean'
    $o=@(& lean --trust=0 -j1 -M256 -o (Join-Path $cache ($m+'.olean')) $src 2>&1 | ForEach-Object {"$_"})
    if ($LASTEXITCODE -or ($o -join ' ') -match '\berror:' -or ($o -join ' ') -match '\bsorryAx\b') {
      $o | Tee-Object -FilePath $log -Append
      throw "Failed $m"
    }
    $diagnostics=($o -join ' ')
    $warnings+=[regex]::Matches($diagnostics,'\bwarning:').Count
    $reports=[regex]::Matches($diagnostics,'depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms')
    foreach ($r in $reports) {
      if ($r.Groups[1].Success) { foreach ($a in ($r.Groups[1].Value -split ',')) {
        if ($a.Trim() -cnotin @('propext','Quot.sound','Classical.choice')) { throw "Nonstandard dependency in $m : $a" }
      } }
    }
    $count+=$reports.Count
    if ($m -ceq 'Audit') { $audited=$reports.Count }
    @("PASS $([int](++$i)) $m")+$o | Add-Content -LiteralPath $log -Encoding utf8
    if ($i % 25 -eq 0) { "PASS $i/$($script:need.Count) $m" }
  }
  if ($audited -ne 14) { throw "Expected 14 main-entry reports; received $audited" }
  "PASS Lean: $i modules, $count reports ($audited main-entry reports), $warnings lint warnings." |
    Tee-Object -FilePath $log -Append
  Push-Location (Join-Path $PSScriptRoot 'checks')
  try {
    $runs=@(@('verify_residue_fixed_words.py'),@('flower_pump_check.py'),@('flower_vertex_edge_check.py'),
      @('even_twin_exact_probe.py','0'),@('even_twin_exact_probe.py','0','--negative'),
      @('even_twin_exact_probe.py','5'))
    foreach ($test in $runs) {
      $o=@(& $Python -B @test 2>&1 | ForEach-Object {"$_"})
      $rc=$LASTEXITCODE
      @("Independent check: "+($test -join ' '))+$o | Add-Content -LiteralPath $log -Encoding utf8
      if ($rc) { $o; throw ('Independent check failed: '+($test -join ' ')) }
    }
  } finally { Pop-Location }
  'PASS independent checks, including intentional rejection controls.' | Tee-Object -FilePath $log -Append
} finally {
  $env:LEAN_PATH=$before
  $mutex.Dispose()
}

# Long-cycle saturation in balanced complete multipartite graphs

**thriller1982** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)

This proof package studies relative saturation for the **family of all simple cycles of length at least `ℓ`**, not saturation for a single cycle length. The balanced host has `k` independent parts of size `n` and includes every edge between distinct parts.

## Results

For `k ≥ 3` and `16 ≤ ℓ ≤ kn`, every saturated graph has at least `kn + ⌈ℓ/4⌉` edges, and at least one more edge for even `ℓ`. For every odd `m ≥ 5`:

- At `ℓ = 8m − 1`, the minimum is `kn + 2m` for `3 ≤ k ≤ 6m, n ≥ 4m`.
- At `ℓ = 8m`, the tripartite minimum is `3n + 2m + 1` for `n ≥ 6m − 1`.

| Threshold | Host | Minimum |
|---|---|---|
| 19 | `3 ≤ k ≤ 15, n ≥ 10` | `kn + 5` |
| 20 | `k=3, n ≥ 14` | `3n + 6` |
| 33 | `3 ≤ k ≤ 27, n ≥ 18` | `kn + 9` |
| 34 | `k=3, n ≥ 26` | `3n + 10` |
| 53 | `3 ≤ k ≤ 42, n ≥ 28` | `kn + 14` |
| 54 | `k=3, n ≥ 41` | `3n + 15` |

The comparison is with [Xu–He–Lu, public arXiv v2, Conjecture 6.4](https://arxiv.org/html/2410.11194v2#S6). In that conjecture's parameter domain the two families contradict the proposed values for arbitrarily large `n`. This is not an assertion about the final journal text or absolute priority. The remaining parameter ranges are not claimed; the strict lower bound at threshold 18 has no matching witness here.

## Read and reproduce

- [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf)
- [Model and theorem alignment](REVIEW.md) · [Assembly and verification results](BUILD-RESULTS.md)
- `Audit.lean` checks the public theorem statements and their dependencies. The other Lean files are exactly its bundled project dependency closure.
- In PowerShell 7, activate **Lean 4.14.0**, and run `./verify.ps1 -Clean`. The verifier uses an empty output directory, one Lean worker, the 256 MiB Lean limit and `--trust=0`. Python 3 is needed for the separate finite checks. To use a separately installed interpreter, pass `-Python <executable>`. The optional `-BuildRoot` places output outside the source folder.
- The check scripts and literal inputs live in `checks/`. They do not substitute for the parameterized Lean theorems.

Code and build tooling: [MIT](LICENSE). Original papers and narrative documentation: [CC BY 4.0](LICENSE-DOCS.md). See [CITATION.cff](CITATION.cff) for attribution.

## Citation

Cite the archived v1.0.0 proof package: [DOI 10.5281/zenodo.24964431](https://doi.org/10.5281/zenodo.24964431). The [GitHub v1.0.0 release](https://github.com/thriller1982/multipartite-long-cycle-saturation/releases/tag/v1.0.0) contains the same archive.

# SPDX-License-Identifier: MIT
"""Emit bounded, typed witnesses for the two fixed gap bases."""
import argparse
import json
from pathlib import Path
from independent_probe import limit_windows

def load_graph(r):
    edges = json.loads(Path(f"residue-fixed-{r}-edges.json").read_text(encoding="utf-8-sig"))
    index = {frozenset((u,v)): j for j, (u,v) in enumerate(edges)}
    if len(index) != len(edges):
        raise ValueError("repeated edge")
    return edges, index

def read_words(r, k):
    with Path(f"residue-fixed-{r}-{k.lower()}.jsonl").open(encoding="utf-8-sig") as f:
        rows = [json.loads(line) for line in f]
    out = {tuple(key): p for key,p in rows}
    if len(out) != len(rows):
        raise ValueError("repeated key")
    return out

def render_names(r, s):
    ns = f"LongCyclePartite.TwinTransfer.ResidueGap.Concrete{r}"
    body = [f"import ResidueConcrete{r}", "import ResidueIndexedWords", "",
            f"namespace {ns}", ""]
    body.extend(f"def v{i} : Fin {r} := ⟨{i}, by decide⟩" for i in range(r))
    body.append("")
    body.extend(f"def e{i} : Fin {s} := ⟨{i}, by decide⟩" for i in range(s))
    body.extend(["", f"end {ns}", ""])
    return "\n".join(body)

def render_chunk(r, s, k, number, block, word, index):
    ns = f"LongCyclePartite.TwinTransfer.ResidueGap.Concrete{r}"
    body = [f"import ResidueNames{r}", "", f"namespace {ns}", ""]
    for i,j in block:
        p = word[i,j]
        hops = [index[frozenset((a,b))] for a,b in zip(p,p[1:])]
        args = f"{'e' if k == 'P' else 'v'}{i} e{j}"
        vs = ", ".join(f"v{u}" for u in p)
        es = ", ".join(f"e{e}" for e in hops)
        body += [f"theorem {k.lower()}{i}_{j} : {k.lower()}Goal base {args} :=",
                 f"  {k.lower()}Indexed_sound base (p:=[{vs}])",
                 f"    (q:=[{es}]) (by decide)", ""]
    if number == 0:
        i,j = block[0]
        p = word[i,j]
        hops = [index[frozenset((a,b))] for a,b in zip(p,p[1:])]
        bad = [j] + hops[1:]
        args = f"{'e' if k == 'P' else 'v'}{i} e{j}"
        vs = ", ".join(f"v{u}" for u in p)
        es = ", ".join(f"e{e}" for e in bad)
        body += [f"theorem negative{k} : {k.lower()}Indexed base {args} [{vs}]",
                 f"    [{es}] = false := by decide", f"#print axioms negative{k}", ""]
    body.extend([f"end {ns}", ""])
    return "\n".join(body)

def make_cover(variable, suffix, nums, core, lo_hi, relation=None):
    nlist = list(nums)
    disj = " ∨ ".join(f"{variable}.val = {j}" for j in nlist)
    layout = [f"  have cases : {disj} := by", f"    have hi := {variable}.isLt"]
    if lo_hi is not None:
        layout.append(f"    have lo : {lo_hi} < {variable}.val := low")
    layout.append("    omega")
    if len(nlist) > 1:
        layout.append("  rcases cases with " + "|".join(["h"] * len(nlist)))
    for j in nlist:
        bullet = "  · " if len(nlist)>1 else "  "
        pad = "    " if len(nlist)>1 else "  "
        h = "h" if len(nlist)>1 else "cases"
        layout += [f"{bullet}have eq : {variable} = {suffix}{j} := Fin.ext {h}",
                   f"{pad}rw [eq]" + (f" at {relation} ⊢" if relation else ""),
                   f"{pad}exact {core(j)}"]
    return layout

def chunked_aggregate(r, s, k, row_files, indices, ns):
    """Keep the large top-level Fin exhaustiveness proof within the kernel cap."""
    is_p = k == "P"
    bind = (f"(i j : Fin {s}) (low : i.val < j.val)" if is_p
            else f"(i : Fin {r}) (j : Fin {s})")
    goal = f"{k.lower()}Goal base i j"
    rows = [f"import {d}" for d in row_files] + ["", f"namespace {ns}"]
    end = len(indices)
    starts = range(0, end, 4)
    for block, start in enumerate(starts):
        stop = min(start + 4, end)
        lo = "lo" if start else "_lo"
        hi = "_hi" if not is_p and stop == r else "hi"
        rows += ["", f"private theorem cover{k}Block{block} {bind}",
                 f"    ({lo} : {start} ≤ i.val) ({hi} : i.val < {stop}) : {goal} := by"]
        part = make_cover("i", "e" if is_p else "v", range(start, stop),
                          lambda i: f"cover{k}{i} j" + (" low" if is_p else ""),
                          None, "low" if is_p else None)
        rows += [part[0].removesuffix("by") + "by omega"] + part[3:]
    bound = "by have hj := j.isLt; omega" if is_p else "i.isLt"
    rows += ["", f"theorem all{k} {bind} : {goal} := by", f"  have last : i.val < {end} := {bound}"]
    for block, start in enumerate(starts):
        last = min(start + 4, end)
        call = f"cover{k}Block{block} i j" + (" low" if is_p else "") + " (by omega)"
        if last < end:
            rows += [f"  by_cases h{block} : i.val < {last}", f"  · exact {call} h{block}"]
        else:
            rows += [f"  exact {call} last"]
    return rows


def generate_coverage(r, s, k, shards):
    ns = f"LongCyclePartite.TwinTransfer.ResidueGap.Concrete{r}"
    target = s if k == "P" else r
    indices = range(target-1 if k == "P" else target)
    row_files = []
    for i in indices:
        js = range(i+1 if k == "P" else 0,s)
        deps = sorted({shards[i,j] for j in js})
        name = f"ResidueCover{r}{k}{i:02d}"
        statement = (f"theorem coverP{i} (j : Fin {s}) (low : {i}<j.val) : pGoal base e{i} j := by"
                     if k == "P" else f"theorem coverQ{i} (j : Fin {s}) : qGoal base v{i} j := by")
        rows = [f"import {d}" for d in deps] + ["", f"namespace {ns}", "", statement]
        rows += make_cover("j", "e", js, lambda j:f"{k.lower()}{i}_{j}", i if k=="P" else None)
        rows += ["", f"end {ns}", ""]
        Path(f"{name}.lean").write_text("\n".join(rows), encoding="utf-8", newline="\n")
        row_files.append(name)
    name = f"ResidueCover{r}{k}"
    statement = (f"theorem allP (i j : Fin {s}) (low : i.val<j.val) : pGoal base i j := by"
                 if k == "P" else f"theorem allQ (i : Fin {r}) (j : Fin {s}) : qGoal base i j := by")
    rows = [f"import {d}" for d in row_files] + ["", f"namespace {ns}", "", statement]
    if k == "P":
        rows += [f"  have ilo : i.val < {s-1} := by", "    have h := j.isLt", "    omega"]
    rows += make_cover("i", "e" if k=="P" else "v", indices,
                       lambda i:f"cover{k}{i} j" + (" (by exact low)" if k=="P" else ""),
                       None, "low" if k=="P" else None)
    if len(indices) >= 28:
        rows = chunked_aggregate(r, s, k, row_files, indices, ns)
    rows += ["", f"#print axioms all{k}", f"end {ns}", ""]
    Path(f"{name}.lean").write_text("\n".join(rows), encoding="utf-8", newline="\n")
    return row_files + [name]


def emit(r, per, prototype):
    edges, index = load_graph(r)
    s = len(edges)
    manifest = [f"ResidueNames{r}"]
    Path(f"{manifest[0]}.lean").write_text(render_names(r,s), encoding="utf-8", newline="\n")
    for k in ("P","Q"):
        words = read_words(r,k)
        keys = [(i,j) for i in range(s if k=="P" else r)
                      for j in range(i+1 if k=="P" else 0,s)]
        if set(words) != set(keys):
            raise ValueError("wrong key coverage")
        if prototype:
            keys = keys[:per]
        shards = {}
        for q in range(0, len(keys), per):
            chunk = keys[q:q+per]
            block = q//per
            name = f"ResidueWords{r}{k}{block:03d}"
            text = render_chunk(r,s,k,block,chunk,words,index)
            Path(f"{name}.lean").write_text(text, encoding="utf-8", newline="\n")
            manifest.append(name)
            shards.update((key,name) for key in chunk)
        if not prototype:
            manifest.extend(generate_coverage(r,s,k,shards))
    tail = "prototype" if prototype else "full"
    Path(f"residue-fixed-{r}-{tail}-modules.txt").write_text(
        "\n".join(manifest)+"\n", encoding="utf-8", newline="\n")
    print(f"{r}: generated {len(manifest)} modules ({tail})")

if __name__ == "__main__":
    limit_windows()
    cli = argparse.ArgumentParser()
    cli.add_argument("--chunk", type=int, choices=range(1,13), default=6)
    cli.add_argument("--prototype", action="store_true")
    args = cli.parse_args()
    for size in (18,28):
        emit(size,args.chunk,args.prototype)



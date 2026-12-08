# SPDX-License-Identifier: MIT
"""Independently read fixed words; never invoke search or regenerate input."""
from independent_probe import limit_windows
limit_windows()
from itertools import combinations, product
from pathlib import Path
import json
from residue_fixed_lean_shards import chunked_aggregate
def pair(e): return tuple(sorted(e))
for n in (18, 28):
    E = json.loads(Path(f'residue-fixed-{n}-edges.json').read_text(encoding='utf-8-sig'))
    s = len(E)
    ix = {pair(e): j for j, e in enumerate(E)}
    assert s == 3*n//2 == len(ix)
    assert all(len(e)==2 and e[0]!=e[1] and all(type(v) is int and 0<=v<n for v in e) for e in E)
    for k in ('p','q'):
        expected = list(combinations(range(s),2) if k=='p' else product(range(n),range(s)))
        data = [json.loads(z) for z in Path(f'residue-fixed-{n}-{k}.jsonl').read_text(encoding='utf-8-sig').splitlines()]
        assert [tuple(k) for k,_ in data] == expected
        def good(a,b,w):
            if not w or len(w)!=len(set(w)) or any(type(v) is not int or not 0<=v<n for v in w): return False
            bad = {b}
            if k=='p': bad.add(a)
            start = w[0] in E[a] if k=='p' else w[0]==a
            need = n-2 if k=='p' else n-1-(a in E[b])
            return start and w[-1] in E[b] and len(w)>=need and all(ix.get(pair(e),-1) not in bad|{-1} for e in zip(w,w[1:]))
        assert all(good(*p,w) for p,w in data)
        (a,b), w = data[0]
        assert not good(a,b,[w[0]]+w)
        print(f'PASS {n} {k.upper()} {len(data)} unique keys / routes; duplicate-vertex negative rejected.')
        if n==28:
            K = k.upper()
            names = [f'ResidueCover{n}{K}{i:02d}' for i in range(s-1 if k=='p' else n)]
            actual = Path(f'../ResidueCover{n}{K}.lean').read_text(encoding='utf-8-sig').rstrip()
            generated = '\n'.join(chunked_aggregate(n,s,K,names,range(len(names)),
               f'LongCyclePartite.TwinTransfer.ResidueGap.Concrete{n}') + ['',f'#print axioms all{K}',
               f'end LongCyclePartite.TwinTransfer.ResidueGap.Concrete{n}']).rstrip()
            assert actual==generated, K
            print('PASS aggregate generator matches compiled source:', K)

# SPDX-License-Identifier: MIT
"""Standalone certificate check: no frontier solver, orbits or graph search."""
import json
from itertools import combinations,product
from pathlib import Path
from independent_probe import limit_windows

def e(a,b):return tuple(sorted((a,b)))

def local(j,t,m):
    if t<3:return e(4*j,4*j+1+t)
    v=t-3
    return e(4*j+1+v,4*((j+1)%m)+1+((0,2,1)[v] if j+1==m else v))

def expected():
    for a,b in combinations(range(6),2):
        for c in (3,5,7):yield (0,a,b,0,c)
    for a,b,g,c in product(range(6),range(6),range(8),range(1,8)):
        if (g+c)%2==0 and g+c>=2:yield (1,a,b,g,c)

def verify(key,p):
    mode,a,b,g,c=key
    m=2+c if mode==0 else 3+g+c
    ed={local(j,t,m) for j in range(m) for t in range(6)}
    A=local(1,a,m)
    B=local(1 if mode==0 else 2+g,b,m)
    assert A!=B and A in ed and B in ed
    assert len(p)==len(set(p)) and len(p)>=4*m-1 and all(0<=u<4*m for u in p)
    assert all(e(x,y) in ed-{A,B} for x,y in zip(p,p[1:]))
    assert (p[0] in A and p[-1] in B) or (p[0] in B and p[-1] in A)

def pumps():
    ed={e(4*j,4*j+1+t) for j in range(2) for t in range(3)} | {e(1+t,5+t) for t in range(3)}
    for a,b,c in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)):
        X=[a+1,a+5,4,c+5,c+1,0,b+1,b+5]
        assert set(X)==set(range(8)) and all(e(x,y) in ed for x,y in zip(X,X[1:]))
        Y=[a+1,0,c+1,c+5,4,a+5]
        Z=[b+1,b+5]
        assert set(Y+Z)==set(range(8)) and len(set(Y+Z))==8
        assert all(e(x,y) in ed for Q in (Y,Z) for x,y in zip(Q,Q[1:]))
    print('Both local strip templates verified under all 6 tip permutations.')

if __name__=='__main__':
    limit_windows()
    allowed=set(expected())
    seen=set()
    lines=Path('FLOWER-PUMP-TEMPLATES.json').read_text(encoding='utf-8').splitlines()
    for row in lines:
        k,p=json.loads(row)
        k=tuple(k)
        assert k in allowed and k not in seen
        verify(k,p)
        seen.add(k)
    assert seen==allowed and len(seen)==1053
    print(f'{len(seen)} literal paths independently verified; coverage exact.')
    pumps()

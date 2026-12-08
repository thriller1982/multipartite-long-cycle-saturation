# SPDX-License-Identifier: MIT
"""Standalone marked vertex-edge witness verifier (does not import a generator)."""
import json
from itertools import product
from pathlib import Path
from independent_probe import limit_windows
from flower_pump_check import e,local

def expected():
    for v,t,c in product(range(4),range(6),(3,5,7)):yield (0,v,t,0,c)
    for mode,v,t,g,c in product((1,2),range(4),range(6),range(8),range(1,8)):
        if (g+c)%2==0 and g+c>=2:yield (mode,v,t,g,c)

def verify(key,p):
    mode,v,t,g,c=key
    m=2+c if mode==0 else 3+g+c
    ed={local(j,t,m) for j in range(m) for t in range(6)}
    A=4*(2+g if mode==2 else 1)+v
    B=local(2+g if mode==1 else 1,t,m)
    assert B in ed and 0<=A<4*m
    assert len(p)==len(set(p)) and len(p)>=4*m-int(A in B) and all(0<=u<4*m for u in p)
    assert all(e(x,y) in ed-{B} for x,y in zip(p,p[1:]))
    assert (p[0]==A and p[-1] in B) or (p[-1]==A and p[0] in B)
    if mode==0: assert (A in B)==(t<3 and v in (0,t+1) or t>=3 and v==t-2)
    if mode==1: assert (A in B)==False
    if mode==2: assert (A in B)==(g==0 and t>=3 and v==t-2)

if __name__=='__main__':
    limit_windows()
    allowed=set(expected())
    seen=set()
    lines=Path('FLOWER-VERTEX-EDGE-TEMPLATES.json').read_text(encoding='utf-8').splitlines()
    for row in lines:
        k,p=json.loads(row)
        k=tuple(k)
        assert k in allowed and k not in seen
        verify(k,p)
        seen.add(k)
    assert seen==allowed and len(seen)==1416
    print(f'{len(seen)} literal marked vertex-edge paths independently verified; coverage exact.')

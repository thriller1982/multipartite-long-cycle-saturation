# SPDX-License-Identifier: MIT
"""Direct one-twin even-threshold audit. Bounded and independent of Lean."""
from hamilton_probe import flower,petersen
from independent_probe import limit_windows
from functools import lru_cache
from itertools import combinations,product
from time import monotonic
import sys

def verify(data,n,neg=False):
    r,old_edges=data
    assert n>=max(r+2,len(old_edges)-1) and len(old_edges)==3*r//2
    ell=2*r
    full=list(product(range(3),range(n)))
    old=[(0,j) for j in range(r)]
    ordinary=[(1,j) for j in range(len(old_edges)-1)]
    special=[(2,j) for j in range(1 if neg else 2)]
    relay=[(0,r),(0,r+1)]
    inner=old+ordinary+special+relay
    core=set(inner)
    assert len(inner)==len(core)
    adj={u:set() for u in full}
    def add(x,y):
        assert x[0]!=y[0] and y not in adj[x]
        adj[x].add(y);adj[y].add(x)
    for (a,b),m in zip(old_edges[1:],ordinary,strict=True):
        add(old[a],m);add(old[b],m)
    for m in special:
        a,b=old_edges[0]
        add(old[a],m);add(old[b],m)
    add(ordinary[1],relay[0]);add(special[0],relay[1])
    roots=[ordinary[0],relay[0],relay[1]]
    reps={}
    ref={}
    for x in full:
        if x in core:
            ref[x]=x
        else:
            add(x,roots[x[0]])
            ref[x]=reps.setdefault(x[0],x)
    ids={u:1<<j for j,u in enumerate(full)}
    calls=0
    start=monotonic()
    @lru_cache(maxsize=16384)
    def path(u,v,blocked):
        nonlocal calls
        if blocked and (u not in core or v not in core):return False
        @lru_cache(maxsize=16384)
        def dfs(x,vis):
            nonlocal calls
            calls+=1
            if calls%4096==0 and (calls>24000000 or monotonic()-start>40):
                raise TimeoutError
            if x==v:return vis.bit_count()>=ell
            return any(not (vis&ids[y]) and (y==v or y in core) and
                not (blocked and x==u and y==v) and dfs(y,vis|ids[y]) for y in adj[x])
        try:return dfs(u,ids[u])
        finally:dfs.cache_clear()
    existing=missing=0
    failures=[]
    for u,v in combinations(full,2):
        if v in adj[u]:
            existing+=1
            assert not path(ref[u],ref[v],True),('forbidden cycle',u,v)
        elif u[0]!=v[0]:
            missing+=1
            if not path(ref[u],ref[v],False):
                failures.append((u,v))
    assert existing==3*n+r//2+1-int(neg)
    assert bool(failures)==neg,(ell,len(failures),failures[:8])
    print(f'L={ell}, n={n}, twin={not neg}: {existing} edges; {missing} missing; {len(failures)} failures; {calls} states.')
    if failures:print(f'Negative-control sample: {failures[:5]}')

if __name__=='__main__':
    limit_windows()
    kind=int(sys.argv[1]) if len(sys.argv)>1 else 0
    data=flower(kind) if kind else petersen()
    n=3*data[0]//2-1
    try:verify(data,n,'--negative' in sys.argv)
    except TimeoutError:
        print(f'BUDGET exceeded at {kind}; no completeness claim.')
        sys.exit(2)

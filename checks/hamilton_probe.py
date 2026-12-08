# SPDX-License-Identifier: MIT
"""Fixed-budget direct audit of sparse Hamilton cores, independent of the transfer lemma."""
from independent_probe import limit_windows
from functools import lru_cache
from itertools import combinations
from time import monotonic

def petersen():
    return 10, (
        [(j,(j+1)%5) for j in range(5)] +
        [(j+5,(j+2)%5+5) for j in range(5)] +
        [(j,j+5) for j in range(5)]
    )

def flower(m):
    center, a, c, d = (lambda r: lambda j:4*j+r)(0), (lambda j:4*j+1), (lambda j:4*j+2), (lambda j:4*j+3)
    pairs=[]
    for j in range(m):
        pairs.extend((center(j), tip(j)) for tip in (a,c,d))
        pairs.append((a(j),a((j+1)%m)))
        if j<m-1:
            pairs.extend([(c(j),c(j+1)),(d(j),d(j+1))])
    pairs.extend([(c(m-1),d(0)),(d(m-1),c(0))])
    return 4*m,pairs

def core_audit(ell, edges):
    nbs=[set() for _ in range(ell)]
    for x,y in edges:
        assert x!=y and y not in nbs[x]
        nbs[x].add(y); nbs[y].add(x)
    assert all(len(s)==3 for s in nbs)
    ctr=0
    start=monotonic()
    def has(x,y,minimum,skip):
        nonlocal ctr
        @lru_cache(maxsize=65536)
        def dfs(u,vis):
            nonlocal ctr
            ctr+=1
            if ctr%8192==0 and (ctr>25_000_000 or monotonic()-start>25):
                raise RuntimeError(f'path budget exceeded on {ell} vertices')
            if u==y:
                return vis.bit_count()>=minimum
            for z in nbs[u]:
                if not vis>>z&1 and not (skip and u==x and z==y):
                    if dfs(z,vis|1<<z):
                        return True
            return False
        ok=dfs(x,1<<x)
        dfs.cache_clear()
        return ok
    for x,y in combinations(range(ell),2):
        if y in nbs[x]:
            assert not has(x,y,ell,True), ('has Hamilton cycle',ell,x,y)
            assert has(x,y,ell-1,True), ('fails edge-path',ell,x,y)
        else:
            assert has(x,y,ell,False), ('fails nonedge-path',ell,x,y)
    return len(edges),ell*(ell-1)//2,ctr

if __name__=='__main__':
    limit_windows()
    for name,obj in [('Petersen',petersen()),('flower J5',flower(5))]:
        e,p,ctr=core_audit(*obj)
        print(f'{name}: {obj[0]} vertices, {e} edges, {p} vertex pairs checked ({ctr} states).')

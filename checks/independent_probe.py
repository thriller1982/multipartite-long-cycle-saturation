# SPDX-License-Identifier: MIT
"""Fixed-budget, explicit path search; no special-case graph lemmas in search."""
import ctypes as c
from ctypes import wintypes as w
import itertools as it
import time
from functools import cache

def limit_windows():
    class Basic(c.Structure):
        _fields_ = [('p',c.c_longlong),('j',c.c_longlong),('flags',w.DWORD),
                    ('min',c.c_size_t),('max',c.c_size_t),('active',w.DWORD),
                    ('aff',c.c_size_t),('priority',w.DWORD),('scheduling',w.DWORD)]
    class Ext(c.Structure):
        _fields_ = [('basic',Basic),('iocounters',c.c_ulonglong*6),
                    ('proc',c.c_size_t),('job',c.c_size_t),
                    ('peak_proc',c.c_size_t),('peak_job',c.c_size_t)]
    dll=c.WinDLL('kernel32',use_last_error=True)
    dll.CreateJobObjectW.restype=dll.GetCurrentProcess.restype=w.HANDLE
    dll.SetInformationJobObject.argtypes=[w.HANDLE,c.c_int,c.c_void_p,w.DWORD]
    dll.AssignProcessToJobObject.argtypes=[w.HANDLE,w.HANDLE]
    job=dll.CreateJobObjectW(None,None)
    x=Ext()
    x.basic.flags=0x100
    x.proc=256*1024**2
    if not job or not dll.SetInformationJobObject(job,9,c.byref(x),c.sizeof(x)) or not dll.AssignProcessToJobObject(job,dll.GetCurrentProcess()):
        raise c.WinError(c.get_last_error())

def make(h,k,n,even=False,negative=False):
    a=[(0,j) for j in range(h)]
    b=[(1,0)]+[(2,j) for j in range(h+int(even))]
    v=list(it.product(range(k),range(n)))
    core=set(a+b)
    g={x:set() for x in v}
    def edge(x,y):
        assert x!=y and x[0]!=y[0]
        g[x].add(y)
        g[y].add(x)
    for x,y in it.product(a,b): edge(x,y)
    if even and not negative: edge(b[0],b[1])
    other=iter(b[1:])
    roots=[next(other) for _ in range(2)]+[b[0]]+[next(other) for _ in range(3,k)]
    if not even and negative:
        roots[0]=roots[1]
    for x in v:
        if x not in core: edge(x,roots[x[0]])
    return v,g

def verify(h,k,n,even=False,negative=False):
    ell=2*h+1+int(even)
    v,g=make(h,k,n,even,negative)
    calls=0
    start=time.monotonic()
    keys={x:i for i,x in enumerate(v)}
    leaf_rep={}
    rep={}
    for x in v:
        if len(g[x])==1:
            # Degree-one vertices cannot occur inside a simple path.
            key=(x[0],next(iter(g[x])))
            rep[x]=leaf_rep.setdefault(key,x)
        else:
            rep[x]=x
    saved={}
    def longpath(x,y,blocked=False):
        nonlocal calls
        if blocked and (len(g[x])==1 or len(g[y])==1): return False
        x,y=rep[x],rep[y]
        key=x,y,blocked
        if key in saved:return saved[key]
        @cache
        def visit(u,mask):
            nonlocal calls
            calls+=1
            if calls%8192==0 and (calls>10_000_000 or time.monotonic()-start>10):
                raise RuntimeError(f'search budget exceeded: {h,k,n,even}')
            if u==y: return mask.bit_count()-1>=ell-1
            for z in g[u]:
                bit=1<<keys[z]
                if not mask&bit and not (blocked and u==x and z==y) and (z==y or len(g[z])>1):
                    if visit(z,mask|bit): return True
            return False
        result=visit(x,1<<keys[x])
        visit.cache_clear()
        saved[key]=result
        return result
    missing=0
    edges=0
    failed=0
    for x,y in it.combinations(v,2):
        if y in g[x]:
            edges+=1
            assert not longpath(x,y,True), ('forbidden cycle', h,k,n,x,y)
        elif x[0]!=y[0]:
            missing+=1
            failed+=not longpath(x,y)
    if negative:
        assert failed, ('negative accepted', h,k,n,even)
    else:
        assert not failed, ('not saturated', h,k,n,even,failed)
        hyp= k*n-ell+1+((ell-2)//2)**2+2*(ell-1-2*((ell-2)//2))*((ell-2)//2)
        assert edges==hyp-(0 if even else h-2), (h,k,n,even,edges,hyp)
    return edges,missing,failed

if __name__=='__main__':
    limit_windows()
    cases=[]
    for even in (False,True):
        for h in range(2 if even else 3,6):
            for k in range(3,h+2+int(even)):
                for n in (h+int(even),h+2,h+4):
                    cases.append((h,k,n,even))
    counts=[verify(*case) for case in cases]
    neg1=verify(3,3,5,False,True)
    neg2=verify(2,3,5,True,True)
    print(f'{len(cases)} graphs; {sum(e for e,_,_ in counts)} existing edges checked for long cycles; '
          f'{sum(m for _,m,_ in counts)} admissible nonedges checked for saturation.')
    print(f'Negative controls rejected: same support ({neg1[2]} unsaturated pairs); '
          f'missing special B-edge ({neg2[2]} unsaturated pairs).')

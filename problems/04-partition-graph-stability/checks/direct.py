"""Direct Ferrers enumeration from the definition of H, no coordinate lift.
Python >=3.10. Does not use the arXiv ancillary program or formulas for counts.
"""
from math import isqrt
from collections import defaultdict
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def all_parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((a,) + tail for a in range(min(n,bound),0,-1)
                 for tail in all_parts(n-a, a))

def labels(P):
    # Multiplicities and gaps are read from the actual positive rows.
    sizes = sorted(set(P), reverse=True)
    r = len(sizes)
    G = tuple(i for i,(x,y) in enumerate(zip(sizes,sizes[1:]+[0]),1)
              for _ in range(x-y-1))
    M = tuple(r-i for i,x in enumerate(sizes) for _ in range(P.count(x)-1))
    return (r, G, M)

def graph(q, k):
    t = isqrt(4*q+1) - 1
    by_size = {}
    for n in range(q+1):
        for P in all_parts(n,n):
            by_size.setdefault((n,len(set(P))),[]).append(P)
    pts = {}
    for (n,a), Ps in by_size.items():
        for U in Ps:
            for V in by_size.get((q-n,t-a),[]):
                _, A,B=labels(U)
                _, C,D=labels(V)
                key=(a-k,A,B,C,D)
                assert key not in pts
                pts[key]=frozenset((side,i,j) for side,P in enumerate((U,V))
                                  for i,v in enumerate(P) for j in range(v))
    es = {frozenset((l,r)) for l,r in combinations(pts,2) if len(pts[l]^pts[r])==2}
    return set(pts), es

def main():
    for prod in (False,True):
        print('family', 'product' if prod else 'square')
        print('h  q0 q1 q2 |V|  E0 E1 E2  extra')
        for h in range(0,4+int(prod)):
            ks=range(h+1-int(prod),h+4-int(prod))
            qs=[k*(k+int(prod))+h for k in ks]
            (v0,e0),(v1,e1),(v2,e2)=[graph(q,k) for q,k in zip(qs,ks)]
            assert v0==v1==v2 and e0>=e1==e2
            diff=len(e0-e1)
            if not (prod and h==0):
                assert diff == (4*h*h-2*h+2 if prod else 2*h*h+h+1)
            else:
                assert diff==0 and qs[0]==0 # harmless extension for testing
            print(h,*qs,len(v0),len(e0),len(e1),len(e2),diff,flush=True)
            all_parts.cache_clear()
    print('direct tests passed')
if __name__=='__main__':
    main()

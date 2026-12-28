#!/usr/bin/env python3
"""Standalone exhaustive verification of the small congruence certificate.
No third-party library is imported. Works even if Python assertions are disabled.
Run python3 tools/verify.py [path/to/cover.json]."""
from collections import Counter
from itertools import product
import json, math, sys
from pathlib import Path

def require(ok,what):
    if not ok:
        raise ValueError(what)

def main(path):
    cert=json.loads(Path(path).read_text())
    M,E=cert["M"],cert["E"]
    require(M>0 and len(E)==6 and min(E)>=4, 'bad size')
    F=sorted(E)
    require(all(y>=x+5 for x,y in zip(F,F[1:])), 'bad gap')
    require(cert["h"]==6 and cert["C"]==3 and cert["left"]==[], 'bad parameters')
    # Vary all exponents by M*t. No trust in the stated orders or discrete logs.
    columns=[]
    for q,d,logs,res in cert["res"]:
        require(q>1 and pow(2,M,q)==1, ('shift fails',q))
        v=[pow(2,e,q) for e in E]
        require((2+8*sum(v))%q==0, ('row fails',q))
        require(M%d==0 and pow(2,d,q)==1 and [e%d for e in E]==logs and v==res,('optional audit',q))
        require(all(q%f for f in range(2,math.isqrt(q)+1)),('optional primality',q))
        columns.append((q,v))
    # For each coordinate split 8 as c+(8-c). Weight is extra digit sum.
    wt=[x.bit_count()+(8-x).bit_count()-1 for x in range(9)]
    require(wt==[0,3,2,3,1,3,2,3,0], 'wrong costs')
    counts=Counter()
    freq=Counter()
    for c in product(range(9),repeat=6):
        cost=sum(wt[x] for x in c)
        if cost>3: continue
        counts[cost]+=1
        if c in ((0,)*6,(8,)*6):continue
        hits=[q for q,v in columns if (1+sum(x*y for x,y in zip(c,v)))%q==0]
        require(hits, ('uncovered',c))
        freq[len(hits)]+=1
    print("M bits",M.bit_length(),"minimum E",min(E),"minimum gap",min(y-x for x,y in zip(F,F[1:])))
    print("moduli",len(columns),"range",min(q for q,_ in columns),max(q for q,_ in columns))
    print("checked",9**6,"tuples; low-cost counts (including endpoints)",sorted(counts.items()))
    print("number of witnesses -> tuple count",sorted(freq.items()))
    require(sum(freq.values())==2766,"wrong count")
    print("PASS: all 2766 non-endpoint patterns blocked. No search output trusted.")
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'certificate'/'cover.json')

#!/usr/bin/env python3
"""Proof-independent certificate checks. Uses only the Python standard library.
Optional --trees uses NetworkX solely to enumerate unlabeled input trees."""
import argparse
from collections import Counter
from itertools import product,combinations_with_replacement
from pathlib import Path
from random import Random
from math import gcd
import json
from heapq import heapify,heappop,heappush
from construct import solve, modular, moment
from verify import verify
from partitions import partitions
from tree_inventory import center_code, free_counts

def realize(x,y):
    # Unique IDs, degree = 1 + excess. A positive remaining degree greater
    # than one on the opposite side always provides a safe attachment.
    a=len(x)
    degree=[i+1 for i in (*x,*y)]
    unit=[[],[]]
    large=[[],[]]
    for i,d in enumerate(degree):
        (unit if d==1 else large)[int(i>=a)].append(i)
    edges=[]
    while large[0] or large[1]:
        c=0 if unit[0] and large[1] else 1
        u=unit[c].pop()
        v=large[1-c][-1]
        edges.append((u,v))
        degree[v]-=1
        if degree[v]==1:
            large[1-c].pop()
            unit[1-c].append(v)
    edges.append((unit[0].pop(),unit[1].pop()))
    return edges

def prufer(p):
    n=len(p)+2
    d=[1]*n
    for v in p: d[v]+=1
    leaves=[i for i in range(n) if d[i]==1]
    heapify(leaves)
    edges=[]
    for v in p:
        edges.append((heappop(leaves),v))
        d[v]-=1
        if d[v]==1: heappush(leaves,v)
    edges.append(tuple(leaves))
    return edges

def check(n,E,stats,examples):
    labels,trace=solve(n,E)
    cert=dict(n=n,edges=E,labels=labels,branch=trace)
    verify(cert)
    for key in set(trace):
        stats[key]+=1
        if key not in examples and n<=60:
            examples[key]=cert
    return cert

def test_modules(bound,seed):
    count=0
    for m in range(1,bound+1):
        for v in combinations_with_replacement(range(m),m+1):
            g=gcd(m,*(x-v[0] for x in v))
            a=v[0]*(m*(m+1)//2)
            for t in range(a%g,m,g):
                p=modular(list(v),m,t)
                if sorted(p)!=list(range(m+1)) or sum(i*j for i,j in zip(p,v))%m!=t:
                    raise ValueError((m,v,t,p))
                count+=1
    rng=Random(seed)
    randoms=0
    for _ in range(5000):
        m=rng.randint(1,200)
        d=rng.choice([i for i in range(1,m+1) if m%i==0])
        n=rng.randint(m//d+1,m+30)
        center=rng.randrange(1000)
        v=[center+d*rng.randrange(900) for i in range(n)]
        t=moment(v,list(range(n)))
        rng.shuffle(v)
        p=modular(v,m,t)
        if sorted(p)!=list(range(n)) or moment(v,p)%m!=t%m: raise ValueError((m,v,t))
        randoms+=1
    print('modular multiset-target checks',count,'moduli 1..',bound,'random',randoms)

def test_reject():
    base=dict(n=4,edges=[[0,1],[0,2],[0,3]],labels=[1,2,3,4])
    verify(base)
    mutants=[
        dict(labels=[2,1,3,4]),dict(labels=[1,2,2,4]),dict(labels=[1,2,3,5]),
        dict(labels=[True,2,3,4]),dict(edges=[[0,1],[1,0],[0,3]]),
        dict(edges=[[0,1],[0,2],[1,2]]),dict(edges=[[0,1],[0,2],[3,3]]),
        dict(edges=[[0,1],[0,2],[0,4]]),dict(edges=[[0,1],[0,2]]),
        dict(edges=[[0,1],[0,2],[0,3,1]]),dict(n=0)]
    for m in mutants:
        try: verify({**base,**m})
        except ValueError: continue
        raise RuntimeError(('accepted corrupt certificate',m))
    print('negative certificate tests rejected',len(mutants),'of',len(mutants))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--degrees',type=int,default=22)
    parser.add_argument('--modules',type=int,default=7)
    parser.add_argument('--trees',type=int,default=0)
    parser.add_argument('--random',type=int,default=1000)
    parser.add_argument('--seed',type=int,default=20261227)
    parser.add_argument('--examples',type=Path)
    a=parser.parse_args()
    if not __debug__: raise RuntimeError('Please run without -O')
    print('seed',a.seed)
    test_reject()
    if a.modules: test_modules(a.modules,a.seed)
    examples={}
    stats=Counter()
    check(1,[],stats,examples)
    if a.degrees:
        count=0
        for n in range(2,a.degrees+1):
            start=count
            for s in range(1,n//2+1):
                t=n-s
                for x,y in product(partitions(t-1,s),partitions(s-1,t)):
                    # Keep both orders in a tie to test both color orientations.
                    E=realize(x,y)
                    try: check(n,E,stats,examples)
                    except Exception:
                        print('FAILED',x,y)
                        raise
                    count+=1
            print('degree pairs',n,count-start,'cumulative',count,flush=True)
    if a.trees:
        from networkx import nonisomorphic_trees,__version__
        print('networkx',__version__)
        reference=free_counts(a.trees)
        print('free-tree counts independently recomputed, distinct center codes required')
        count=1
        for n in range(2,a.trees+1):
            start=count
            seen=set()
            for T in nonisomorphic_trees(n):
                edges=list(T.edges)
                check(n,edges,stats,examples)
                code=center_code(n,edges)
                if code in seen: raise ValueError(("duplicate",n,code))
                seen.add(code)
                count+=1
            if reference[n]!=len(seen):
                raise ValueError(("count",n,reference[n],len(seen)))
            print('unlabeled trees',n,count-start,'cumulative including singleton',count,flush=True)
    rng=Random(a.seed)
    for i in range(a.random):
        n=rng.randrange(2,401)
        p=[rng.randrange(n) for _ in range(n-2)]
        E=prufer(p)
        if i%3==0:
            E=[e for j,(u,v) in enumerate(E) for e in [(u,n+j),(n+j,v)]]
            n=2*n-1
        perm=list(range(n));rng.shuffle(perm)
        E=[(perm[i],perm[j]) for i,j in E]
        rng.shuffle(E)
        check(n,E,stats,examples)
    print('random including subdivisions',a.random)
    for n in [10000]:
        check(n,[(i,i+1) for i in range(n-1)],stats,examples)
        check(n,[(0,i) for i in range(1,n)],stats,examples)
        check(n,prufer([rng.randrange(n) for _ in range(n-2)]),stats,examples)
        print('large path star random',n)
    print('coverage (traces may include several branches)',json.dumps(stats,sort_keys=True))
    if a.examples:
        a.examples.write_text(json.dumps(examples,indent=2,sort_keys=True)+'\n')
    print('PASS')
if __name__=='__main__': main()

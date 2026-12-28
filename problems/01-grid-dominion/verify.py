#!/usr/bin/env python3
"""Independent finite certificate for Dominion on Grids, Conjecture 1.
No third-party dependencies. A checked period is promoted to all subsequent
lengths by translation equivariance of the exact minimum-cost recurrence and
closure of the tight predecessor set under a full period (see PROOF.md).
"""
from collections import defaultdict

def experiment(w, start, period, delta, first, expected, exceptional=None):
    W=1<<w; full=W-1; mask=W-1; size=W*W
    N=[b|((b<<1)&full)|(b>>1) for b in range(W)]
    pc=[i.bit_count() for i in range(W)]
    subsets=[]
    for required in range(W):
        subsets.append([c for c in range(W) if c&required==required])
    # A state is (a,b), the selections in the last two columns. Zero represents
    # the nonexistent column preceding column 1. INF is represented by None.
    cost=[None]*size; count=[0]*size
    for b in range(W): cost[b]=pc[b]; count[b]=1
    costs={1:cost}; counts={1:count}
    def optimum(c,v):
        eligible=[i for i in range(size) if c[i] is not None and (N[i&mask]|(i>>w))==full]
        q=min(c[i] for i in eligible)
        S={i for i in eligible if c[i]==q}
        return q,sum(v[i] for i in S),S
    for m in range(1,start+period):
        new=[None]*size; ways=[0]*size
        for i,d in enumerate(cost):
            if d is None: continue
            a,b=i>>w,i&mask
            req=full&~(N[b]|a)
            for c in subsets[req]:
                j=(b<<w)|c; val=d+pc[c]
                if new[j] is None or new[j]>val: new[j]=val; ways[j]=count[i]
                elif new[j]==val: ways[j]+=count[i]
        cost,count=new,ways
        costs[m+1]=cost; counts[m+1]=count
    old=costs[start]; new=costs[start+period]
    assert all((a is None and b is None) or (a is not None and b==a+delta) for a,b in zip(old,new))
    c0,n0,S=optimum(old,counts[start]); c1,n1,S1=optimum(new,counts[start+period]); assert S==S1 and c1==c0+delta and n1==n0
    def predecessors(targets):
        targets=set(targets)
        for m in range(start+period-1,start-1,-1):
            before=costs[m]; after=costs[m+1]; prev=set()
            for j in targets:
                b,c=j>>w,j&mask
                for a in range(W):
                    i=(a<<w)|b
                    if (N[b]|a|c)==full and before[i] is not None and before[i]+pc[c]==after[j]: prev.add(i)
            targets=prev
        return targets
    closure=set(S)
    while True:
        grown=closure|predecessors(closure)
        if grown==closure:break
        closure=grown
    assert all(counts[start][i]==counts[start+period][i] for i in closure)
    print(f'w={w}: exact full-vector drift {start}->{start+period} +{delta}; closed states={len(closure)}; stable count={n0}')
    assert n0==expected
    for m in range(first,start+1,period):
        k=(m-1)//period; c,n,_=optimum(costs[m],counts[m]); target=exceptional if k==1 and exceptional is not None else expected
        assert c==delta*k+2 and n==target, (w,m,c,n,delta*k+2,target)
        print(f'  length={m}: optimum={c}, count={n}')
    assert (start-first)%period==0
    return True

if __name__=='__main__':
    assert experiment(5,16,5,6,6,8,13)
    assert experiment(6,15,7,10,8,2)
    assert experiment(7,19,3,5,4,2)
    print('PASS: all three conjectured sequences, all k >= 1, by the recurrence-period argument.')

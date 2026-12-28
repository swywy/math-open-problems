#!/usr/bin/env python3
"""Independent verifier. It ignores every field other than n, edges, labels."""
import json
import sys

def verify(obj):
    n,edges,labels=(obj[key] for key in ('n','edges','labels'))
    if type(n) is not int or n<1:
        raise ValueError('n must be a positive integer')
    if type(edges) not in (list,tuple) or len(edges)!=n-1:
        raise ValueError('incorrect number of edges')
    if (type(labels) not in (list,tuple) or len(labels)!=n
        or not all(type(x) is int for x in labels)
        or set(labels)!=set(range(1,n+1))):
        raise ValueError('labels are not a bijection onto 1..n')
    # Union-find certifies acyclicity. With n-1 edges this also certifies connectivity.
    boss=list(range(n))
    def find(x):
        while boss[x]!=x:
            boss[x]=boss[boss[x]]
            x=boss[x]
        return x
    event=[0]*(n+1)
    direct=0
    for edge in edges:
        if type(edge) not in (list,tuple) or len(edge)!=2:
            raise ValueError('malformed edge')
        u,v=edge
        if not all(type(x) is int and 0<=x<n for x in edge):
            raise ValueError('bad vertex ID')
        a,b=find(u),find(v)
        if a==b:
            raise ValueError('cycle, repeated edge or loop')
        boss[b]=a
        i,j=sorted((labels[u],labels[v]))
        event[i]+=1
        event[j]-=1
        direct+=abs(labels[u]-labels[v])
    total=level=0
    for i in range(1,n+1):
        level+=event[i]
        total+=level
    if level or total!=direct or 2*total!=n*(n-1):
        raise ValueError('edge-length sum mismatch')
    return total

if __name__=='__main__':
    obj=json.load(sys.stdin)
    total=verify(obj)
    print(f"PASS n={obj['n']} edges={len(obj['edges'])} S_direct=S_cuts={total}")

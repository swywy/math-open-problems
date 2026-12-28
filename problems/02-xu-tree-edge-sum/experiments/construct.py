#!/usr/bin/env python3
"""Construct Xu labelings. Uses only Python 3.9+ and integer arithmetic.

Input: JSON {"n": 4, "edges": [[0,1],[1,2],[2,3]]}. Vertex IDs are 0..n-1.
Outputs a JSON certificate with labels in 1..n, accepted by verify.py.
No SAT solver, lookup tables, exhaustive tree search or floating point.
"""
from math import gcd
import json
import sys

def moment(w, p):
    return sum(a*b for a, b in zip(w, p))

def primitive(v, m, target):
    """Permute ranks 0..n-1 modulo m, n>m, differences generating Z/m."""
    n=len(v)
    requested=target
    assert n>m>0
    if m==1:
        return list(range(n))
    # Keep all residue classes, filling positions n-1 down to m+1 with extras.
    first={}
    extra=[]
    for i,x in enumerate(v):
        if x%m in first:
            extra.append(i)
        else:
            first[x%m]=i
    piv=list(first.values())
    ids=piv+extra[:m+1-len(piv)]
    p=[-1]*n
    for rank,i in enumerate(extra[m+1-len(piv):], m+1):
        p[i]=rank
        target-=v[i]*rank
    # Keep one representative of every class if possible. If the duplicated
    # residues all equal S, removing any other item preserves primitivity.
    S=sum(v[i] for i in ids)
    cut=next((i for i in ids[len(piv):] if (S-v[i])%m), None)
    if cut is None:
        cut=next(i for i in piv if (S-v[i])%m)
    p[cut]=m
    ids.remove(cut)
    rest=[v[i] for i in ids]
    step=S-v[cut]
    g=gcd(m,step)
    assert 0<g<m
    r=primitive(rest,g,target)
    delta=(target-moment(rest,r))%m
    assert delta%g==0
    shift=(delta//g)*pow(step//g,-1,m//g)%(m//g)
    for i,j in zip(ids,r):
        p[i]=(j+shift)%m
    assert moment(v,p)%m==requested%m
    return p

def common(v,m):
    return gcd(m,*(x-v[0] for x in v))

def modular(v,m,target):
    """Assign all consecutive ranks realizing target modulo m."""
    c=min(v)
    d=common(v,m)
    t=target-len(v)*(len(v)-1)//2*c
    assert t%d==0 and len(v)>m//d
    p=primitive([(x-c)//d for x in v],m//d,t//d)
    assert sorted(p)==list(range(len(v))) and (moment(v,p)-target)%m==0
    return p

def block_with_zero(w, m, target, h):
    """Ranks within 0..h. Ignore the ranks given to zero-padding."""
    assert h>=len(w)
    return modular(w+[0]*(h+1-len(w)),m,target)[:len(w)]

def two_leaf_sides(x,y,trace):
    """Positive excesses, s>=t, A>=s. Return maps X:[0,A], Y:[1,B]."""
    xs=list(range(len(x)))
    ys=sorted(range(len(y)),key=y.__getitem__,reverse=True)
    A=sum(y)
    P=[-1]*len(x)
    Q=[-1]*len(y)
    offset=0
    while True:
        s,t=len(xs),len(ys)
        assert A>=s>=t
        if not t:
            assert not s
            trace.append('empty')
            break
        j=ys[-1]
        v=y[j]
        a=A-v
        if s<=a+1:
            trace.append('single-block')
            take=[(xs.pop(),v)]
        elif t==1:
            trace.append('one-column')
            u=[x[i] for i in xs]
            p=block_with_zero(u,A,0,A)
            for idx,r in zip(xs,p):
                P[idx]=r
            Q[j]=offset+moment(u,p)//A
            break
        elif s==A:
            assert v>=2
            trace.append('one-spare')
            u=[x[i] for i in xs]
            g=gcd(*u)
            b=sum(y[idx]*g*(k+1) for k,idx in enumerate(ys))
            p=block_with_zero(u,A,b,A)
            shift=(moment(u,p)-b)//A
            assert shift>=0
            for idx,r in zip(xs,p):
                P[idx]=r
            for k,idx in enumerate(ys):
                Q[idx]=offset+shift+g*(k+1)
            break
        else:
            trace.append('modular-block')
            k=s-a+1
            assert 3<=k<=min(s,v) and a>=t
            chosen=xs[-k:]
            del xs[-k:]
            p=block_with_zero([x[i] for i in chosen],v,0,v)
            take=[]
            for idx,r in zip(chosen,p):
                if r:
                    take.append((idx,r))
                else:
                    xs.append(idx)
            assert k-1<=len(take)<=k
        A-=v
        b=sum(x[idx]*r for idx,r in take)
        assert b%v==0 and b>0
        for idx,r in take:
            P[idx]=A+r
        Q[ys.pop()]=offset+b//v
        offset+=sum(x[idx] for idx,r in take)
    S,T=sum(x),sum(y)
    assert len(set(P))==len(x) and all(0<=p<=T for p in P)
    assert len(set(Q))==len(y) and all(1<=q<=S for q in Q)
    assert moment(x,P)==moment(y,Q)
    return P,Q

def near_middle(x,A,exclude_last=False):
    """Place a heavy entry at floor(A/2) if needed. Last index stays put."""
    P=list(range(A+1))
    stop=A if exclude_last else A+1
    i=max(range(stop),key=x.__getitem__)
    P[i],P[A//2]=P[A//2],P[i]
    return P

def no_x_leaf(x,y,trace):
    """Y positive excesses only. Returns ranks and a correction instruction."""
    A=sum(y)
    B=sum(x)
    t=len(y)
    assert len(x)==A+1 and min(x)>=1
    if A==0:
        trace.append('star')
        return [0],[],('none',0,0)
    C=A*(A+1)//2
    move=('none',0,0)
    if max(x)==1:
        trace.append('subdivision')
        P=list(range(A+1))
        b=sum(i*w for i,w in enumerate(y))
        r=(C-b+A-1)//A
        assert 1<=r<=B-t
        Q=list(range(r,r+t))
        gain=moment(y,Q)-C
        if gain%3==2:
            trace.append('suffix-shift')
            j=max(i for i,w in enumerate(y) if w%3)
            for i in range(j,t):
                Q[i]+=1
            gain=moment(y,Q)-C
        assert gain%3!=2 and 0<=gain<2*A
        if gain:
            k=(gain+2)//3
            move=('single-in' if gain%3 else 'single-out',k,gain)
    else:
        G=common(x,A)
        H=gcd(G,*y)
        if C*x[0]%H==0:
            trace.append('congruent')
            h=max(t,G)
            Q=block_with_zero(y,G,C*x[0],h)
            if G==A:
                trace.append('large-spacing')
                P=near_middle(x,A)
            else:
                P=modular(x,A,moment(y,Q))
            gain=0
        else:
            trace.append('parity')
            # Caller has placed a minimum last in x.
            u=x[-1]
            assert min(x)==u and A%2==0 and u%2==1
            D=common(x[:-1],A)
            l=D//2
            assert D%2==0
            h=max(t,l)
            Q=block_with_zero([w//2 for w in y],l,0,h)
            gain=l*(u+2)
            if D==A:
                trace.append('parity-mid')
                P=near_middle(x,A,True)
            else:
                P=modular(x[:-1],A,moment(y,Q)-gain)+[A]
            move=('many-out',l,gain)
        r,rem=divmod(moment(x,P)+gain-moment(y,Q),A)
        assert rem==0 and r>=(move[1] if move[0]=='many-out' else 0) and r+h<=B
        Q=[r+j for j in Q]
    assert moment(y,Q)-moment(x,P)==move[2]
    assert sorted(P)==list(range(A+1))
    assert len(set(Q))==t and all(0<=j<=B for j in Q)
    return P,Q,move

def side_order(pos,ranks,leaves):
    fixed=dict(zip(ranks,pos))
    it=iter(leaves)
    return [fixed[i] if i in fixed else next(it) for i in range(len(pos)+len(leaves))]

def solve(n,edges):
    if type(n)!=int or n<=0 or type(edges) not in (list,tuple) or len(edges)!=n-1:
        raise ValueError('Expected n>=1 and n-1 edges')
    adj=[set() for _ in range(n)]
    for edge in edges:
        if type(edge) not in (list,tuple) or len(edge)!=2:
            raise ValueError('Expected a pair of vertex IDs')
        i,j=edge
        if (type(i)!=int or type(j)!=int or not(0<=i<n and 0<=j<n)
            or i==j or i in adj[j]):
            raise ValueError('Expected simple graph with vertices 0..n-1')
        adj[i].add(j)
        adj[j].add(i)
    if n==1:
        return [1],['singleton']
    color=[-1]*n
    color[0]=0
    queue=[0]
    for i in queue:
        for j in adj[i]:
            if color[j]<0:
                color[j]=1-color[i]
                queue.append(j)
            elif color[j]==color[i]:
                raise ValueError('Not bipartite')
    if len(queue)!=n:
        raise ValueError('Not connected')
    def split(c):
        return ([i for i in range(n) if color[i]==c and len(adj[i])>1],
                [i for i in range(n) if color[i]==c and len(adj[i])==1])
    X,x0=split(0)
    Y,y0=split(1)
    if not y0 or (x0 and len(X)<len(Y)):
        X,Y,x0,y0=Y,X,y0,x0
    X.sort(key=lambda i:-len(adj[i]))
    x=[len(adj[i])-1 for i in X]
    y=[len(adj[i])-1 for i in Y]
    trace=[]
    if x0:
        P,Q=two_leaf_sides(x,y,trace)
        move=('none',0,0)
    else:
        P,Q,move=no_x_leaf(x,y,trace)
    low=side_order(X,P,x0)
    if move[0]=='many-out':
        y0.sort(key=lambda j:low[-1] in adj[j])
    high=side_order(Y,Q,y0)
    mode,k,cost=move
    if mode=='many-out':
        assert all(len(adj[j])==1 and j not in adj[low[-1]] for j in high[:k])
        order=low[:-1]+high[:k]+low[-1:]+high[k:]
    elif mode in ('single-in','single-out'):
        leaf=high[0]
        parent,=adj[leaf]
        low.remove(parent)
        low.insert(len(low)+1-k if mode=='single-in' else 0,parent)
        order=low[:-k]+[leaf]+low[-k:]+high[1:]
    else:
        order=low+high
    trace.append(mode)
    label=[0]*n
    for i,v in enumerate(order,1):
        label[v]=i
    assert sorted(label)==list(range(1,n+1))
    assert sum(abs(label[u]-label[v]) for u,v in edges)==n*(n-1)//2
    return label,trace

if __name__=='__main__':
    obj=json.load(sys.stdin)
    labels,branch=solve(obj['n'],obj['edges'])
    print(json.dumps(dict(n=obj['n'],edges=obj['edges'],labels=labels,branch=branch)))

"""Independent reference counts and collision-free codes for small free trees.

The caller has already checked each input is a tree. Bracket codes of rooted
trees are multisets of child codes, sorted and wrapped in a pair of brackets.
For a free tree use its invariant center (or the unordered pair of halves).
"""
def free_counts(bound):
    # R(z)=z*prod_{m>=1}(1-z**m)**(-r[m]); differentiate logarithmically.
    # The free tree series is R(z)-(R(z)**2-R(z**2))/2.
    out=[0]*(bound+1)
    if not bound:
        return out
    r=[0]*(bound+1)
    div=[0]*(bound+1)
    r[1]=1
    for n in range(1,bound+1):
        if n>1:
            num=sum(div[k]*r[n-k] for k in range(1,n))
            r[n],remainder=divmod(num,n-1)
            if remainder: raise ArithmeticError(n)
        for k in range(n,bound+1,n):
            div[k]+=n*r[n]
        sq=sum(r[k]*r[n-k] for k in range(1,n))
        pairs,remainder=divmod(sq-(r[n//2] if not n%2 else 0),2)
        if remainder: raise ArithmeticError(n)
        out[n]=r[n]-pairs
    return out

def center_code(n,edges):
    if n==1: return b'()'
    adj=[[] for _ in range(n)]
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    d=list(map(len,adj))
    current=[x for x in range(n) if d[x]==1]
    remain=n
    while remain>2:
        if not current: raise ValueError("not a tree")
        remain-=len(current)
        nxt=[]
        for u in current:
            d[u]=0
            for v in adj[u]:
                if d[v]:
                    d[v]-=1
                    if d[v]==1: nxt.append(v)
        current=nxt
    def rooted(u,parent):
        children=[rooted(v,u) for v in adj[u] if v!=parent]
        children.sort()
        return b'('+b''.join(children)+b')'
    if len(current)==1: return rooted(current[0],-1)
    a,b=current
    return b'['+b''.join(sorted((rooted(a,b),rooted(b,a))))+b']'

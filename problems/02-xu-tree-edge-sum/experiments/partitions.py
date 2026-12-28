"""Exploration only. Generate all degree-excess vectors of tree bipartitions."""
from functools import lru_cache
from itertools import product
def partitions(S,n,upto=None):
    if n==0:
        if S==0: yield ()
    elif S==0: yield (0,)*n
    else:
        for i in range(min(S,upto or S),(S+n-1)//n-1,-1):
            for p in partitions(S-i,n-1,i):
                yield (i,)+p
@lru_cache(None)
def spectrum(p):
    if not p: return 1
    s=0
    for i,v in enumerate(p):
        if i and p[i-1]==v: continue
        s|=spectrum(p[:i]+p[i+1:])<<(v*(len(p)-1))
    return s
def scan(k,stats=True):
    fails=[]
    allpairs=0
    for a in range(2,k//2+1):
        b=k-a
        for p,q in product(partitions(b-1,a),partitions(a-1,b)):
            allpairs+=1
            if not (spectrum(p)&spectrum(q)):
                fails.append((p,q))
    if stats:
        print(k,allpairs,len(fails),'nonconst',sum(len(set(p))>1 and len(set(q))>1 for p,q in fails),'both leaves',sum(0 in p and 0 in q for p,q in fails))
    return fails
if __name__=='__main__':
    for n in range(4,31):
        fs=scan(n)
        if n<20: print(*fs[:3],sep='\n')

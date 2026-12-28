import math, sys, itertools
import numpy as np
from sympy import primerange,n_order
import json
from functools import cache
from collections import Counter
h,C=6,3
B=2**C
cost=[C-(x&-x).bit_length()+1 if x else 0 for x in range(B+1)]
pat=np.array([c for c in itertools.product(range(B+1),repeat=h) if sum(cost[i] for i in c)<=C and c<(B//2,)*h and any(c)],dtype=np.int64)
print('patterns',len(pat))
subsets=np.array([s for s in itertools.product([0,1],repeat=h) if 1<=sum(s)<=h//2 and (sum(s)<h//2 or s[0]==0)],dtype=np.int64)
d=pat-B//2; Ds=d.sum(axis=1); Dsub=subsets@d.T; sizes=subsets.sum(axis=1)
def make(q,indices):
    order=int(n_order(2,q))
    logs={pow(2,int(e),q):e%order for e in range(4,8*order+4,8)}
    inv=np.zeros(q,dtype=np.int64)
    for i in range(-24,25):
        if i%q:inv[i%q]=pow(i,-1,q)
    T=Ds[indices][None,:]%q; U=Dsub[:,indices]%q
    candidates=1-((inv[U]*T)%q)
    candidates%=q
    candidates[U==0]=0
    bestCount=0; best=None
    a=-pow(4,-1,q)%q
    for m in range(1,1+h//2):
        which=np.where(sizes==m)[0]; z=candidates[which]
        selfmatch=((U[which]==0) & (T==0)).sum(axis=1)
        count=np.bincount((z+q*np.arange(len(which))[:,None]).ravel(), minlength=len(which)*q).reshape(len(which),q)
        ratio={}
        for y in logs:
            x=(a-m*y)*pow(h-m,-1,q)%q if h>m and (h-m)%q else 0
            if x in logs: ratio[y*pow(x,-1,q)%q]=(x,y)
        if not ratio:continue
        opts=np.array(list(ratio))
        optscores=count[:,opts]+selfmatch[:,None]
        value=int(optscores.max())
        if value>bestCount:
            ii,rr=np.unravel_index(optscores.argmax(),optscores.shape)
            x,y=ratio[opts[rr]]
            vec=tuple(int(t) for t in x+(y-x)*subsets[which[ii]])
            best=(q,order,tuple(logs[u] for u in vec),vec)
            bestCount=value
    return best,bestCount
def add(b):
    global E,M,idx
    q,order,logs,vec=b
    assert pow(2,order,q)==1 and (2+B*sum(vec))%q==0
    assert all(pow(2,u,q)==x for u,x in zip(logs,vec))
    g=math.gcd(order,M)
    for j in range(h):
        assert (logs[j]-E[j])%g==0
        E[j]+= M*((logs[j]-E[j])//g*pow(M//g,-1,order//g)%(order//g))
    M=math.lcm(order,M)
    covered=(1+pat[idx]@np.array(vec))%q==0
    idx=idx[~covered]
    res.append((q,order,logs,vec))
    print(len(res),q,order,vec,'cover',covered.sum(),'left',len(idx), 'bits',M.bit_length(),flush=True)
E=[4]*h; M=8; idx=np.arange(len(pat));res=[]
add((5,4,[0]*h,[1]*h))
for q in primerange(7,150000):
    order=int(n_order(2,q))
    if 8%math.gcd(M,order):continue
    if order>12000 or order<3 or q//order>48:continue
    b,n=make(q,idx)
    if b and n:
        add(b)
    if len(idx)==0:break
    if q > 40000:break
print('outstanding',Counter(tuple(sorted(pat[i])) for i in idx).most_common(40))
print('M',M,'E',E)
json.dump(dict(h=h,C=C,M=M,E=E,res=res,left=pat[idx].tolist()),open('test.json','w'))

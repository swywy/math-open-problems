"""Readable answer function and audit of all scalar rows from both checkers."""
from pathlib import Path
import sys
params = {
    5:  (5, 0, 16, 19, 4, 16, {1:1,5:1,15:1}),
    7:  (7, 0, 11, 25, 4, 11, {1:1,3:1,7:1,10:1}),
    9:  (17,6, 28, 34, 6, 2, {1:1,18:-1,19:1,23:1,27:1}),
    11: (35,20,23, 52, 7, 2, {1:2,2:-1,6:-1,22:-1}),
}
def M(w,n):
    if w not in params or type(n) is not int or n<0: raise ValueError((w,n))
    if n==0:return 0
    p,c,_,_,_,_,t=params[w]
    d=c+(((w*p-1)//4)*n-c)%p
    return (n+4*d)//p+4*t.get(n,0)
def audit():
    logs=Path(__file__).resolve().parents[1]/"logs"
    for name in ("columns","cells"):
        lines=(logs/(name+".log")).read_text().splitlines()
        data={}
        for line in lines:
            if line.startswith("width="):
                w=int(line.split()[0].split("=")[1])
                assert w not in data
                data[w]=[]
            if line[0].isdecimal():
                n,m,e=map(int,line.split())
                assert n==len(data[w]) and m==M(w,n) and e==m-n//params[w][0]
                assert m%4==(w*n)%4 and 0<=m<=w*n
                data[w].append(e)
        assert list(data)==list(params)
        for w,(p,c,k,l,b,n0,exc) in params.items():
            a=data[w]
            assert len(a)==l+p+1 and max(exc)<k and k<=l
            assert all(a[x+p]==a[x] for x in range(k,l+1))
            assert a[k+p-1]!=a[k-1] and max(a[n0:])==b
            assert sum(line.startswith("PASS ") for line in lines)==(8 if name=="columns" else 4)
            start=k+(-k)%p
            residues=[M(w,start+r)-(start+r)//p for r in range(p)]
            assert all(not all(residues[r]==residues[(r+i)%p] for r in range(p)) for i in range(1,p))
            print(name, "w",w,"period",p,"threshold",k,"bound",b,
                  "first equality",next(n for n in range(n0,len(a)) if a[n]==b))
            print("e for n=1,...,k-1:",*a[1:k])
            print("e by n mod p from k:",*residues)
    print("PASS compact formula, periods, least starts and best constants")
if __name__=="__main__":
    if len(sys.argv)==1:audit()
    else:
        w,n=map(int,sys.argv[1:])
        print(M(w,n))

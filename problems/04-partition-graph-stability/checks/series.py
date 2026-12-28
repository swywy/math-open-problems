"""Formal series by two integer algorithms, compared with independent.cpp.
No floating point or numerical evaluation of an infinite product.
"""
import csv
import sys
from pathlib import Path

def coeffs(N):
    # F(x) = prod_{a>=1} (1-x^a)^(-4).
    P=[1]+[0]*N
    for a in range(1,N+1):
        for _ in range(4):
            for u in range(a,N+1): P[u]+=P[u-a]
    # R = x/(1-x), S = x^2/(1-x^2).
    # G[e] = [x^e] (6 + 16 R + 8 R^2 - 2 S).
    G=[6]+[16+8*(e-1)-2*int(e%2==0) for e in range(1,N+1)]
    E=[0]+[sum(P[j]*G[n-1-j] for j in range(n)) for n in range(1,N+1)]
    return P,E

def rank_dp(N):
    # Directly mark each row size that occurs in each of the four partitions.
    # dp[u][r] counts tuples of size u with r total distinct lengths by color.
    dp=[{0:1}]+[{} for _ in range(N)]
    for a in range(1,N+1):
        for _ in range(4):
            for u in range(N-a,-1,-1):
                for d,c in dp[u].items():
                    for s in range(u+a,N+1,a):
                        dp[s][d+1]=dp[s].get(d+1,0)+c
    return ([sum(row.values()) for row in dp],
            [0]+[sum(c*(d+4)*(d+3)//2 for d,c in row.items()) for row in dp[:-1]])

def total(family,h,P,E):
    offsets = (j*j if family=='product' else j*(j+1) for j in range(-h-1,h+2))
    sizes = [h-j for j in offsets if j<=h]
    return len(sizes),sum(P[s] for s in sizes),sum(E[s] for s in sizes)

def main():
    if not __debug__: raise RuntimeError('Do not use -O.')
    N=50
    P,E=coeffs(N)
    assert (P,E)==rank_dp(N)
    print('coefficient and marked-rank algorithms agree through h=50')
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path('evidence/independent.csv')
    with source.open() as f:
        rows=list(csv.DictReader(f))
    groups=set()
    for row in rows:
        family,h=row['family'],int(row['h'])
        assert family in ('square','product') and 0<=h<=N
        assert (family,h) not in groups
        groups.add((family,h))
        cnt,v,e=total(family,h,P,E)
        assert int(row['vertices'])==v and int(row['E1'])==int(row['E2'])==e
        extra=2*h*h+h+1 if family=='square' else (4*h*h-2*h+2 if h else 0)
        assert int(row['E0'])==e+extra
    H=max(h for _,h in groups)
    assert groups=={(f,h) for f in ('square','product') for h in range(H+1)}
    print('all vertex and edge counts agree for',len(rows),'rows through h='+str(H))
    print('labelled comparisons through h='+str(max(int(r['h']) for r in rows if int(r['full_label_test']))))
    print('vertex visits across all runs:',3*sum(int(r['vertices']) for r in rows))
    print('unordered edges counted across all runs:',sum(int(r[i]) for i in ('E0','E1','E2') for r in rows))
    print('full labelled edge entries across all runs:',sum(int(r[i]) for i in ('E0','E1','E2') for r in rows if int(r['full_label_test'])))
    print('h  square_fibres  square_vertices  square_edges  product_fibres  product_vertices  product_edges')
    for h in range(N+1):
        print(h,*total('square',h,P,E),*total('product',h,P,E))

if __name__=='__main__':main()

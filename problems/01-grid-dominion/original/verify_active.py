"""Two exact-count certificates using only the Python 3.10+ standard library.

The two state representations share the fixed-point argument. There are
no clipped counts. The fixed point is taken on the full backwards closure
of every optimal accepting state at phase 0, across the period seam.
"""
from collections import deque

# width, period, shift, comparison start, cyclic support, labelled phase-0 counts
FRONT = [(5,5,6,16,12,[(4,0,4),(5,0,2),(20,0,2)]),
         (6,7,10,15,14,[(10,0,1),(20,0,1)]),
         (7,3,5,16,6,[(20,0,1),(34,0,1)])]
PAIR = [(5,5,6,16,13,[(1,20,2),(16,5,2),(17,4,4)]),
        (6,7,10,15,14,[(1,20,1),(32,10,1)]),
        (7,3,5,19,6,[(8,34,1),(65,20,1)])]


def check(ok, label):
    if not ok:
        raise ValueError(label)


def audit(pair, m, p, q, b, support, expected):
    check((b-1) % p == 0 and b > 1, "base length")
    F = 2**m-1
    masks = range(F+1)
    N = [(x | x >> 1 | x << 1) & F for x in masks]
    choices = [[t for t in masks if t & r == r] for r in masks]
    if pair:
        # (a,s), last two selected columns. Coverage of s is still pending.
        start = 1
        seed = {(0,t):(t.bit_count(),1) for t in masks}
        states = [(a,s) for a in masks for s in masks]
        def needed(x):
            return F ^ (N[x[1]] | x[0])
        def move(x,t):
            return x[1],t
    else:
        # (s,r), last selected column and uncovered rows.
        start = 0
        seed = {(0,0):(0,1)}
        states = [(s,r) for s in masks for r in masks if not (N[s] & r)]
        def needed(x):
            return x[1]
        def move(x,t):
            return t,F ^ (N[t] | x[0])

    edges = {x:[(move(x,t),t.bit_count()) for t in choices[needed(x)]] for x in states}
    h = {start:seed}
    for n in range(start,b+p):
        nxt = {}
        for x,(d,c) in h[n].items():
            for y,w in edges[x]:
                e = d+w
                if y not in nxt or nxt[y][0] > e:
                    nxt[y] = (e,c)
                elif nxt[y][0] == e:
                    nxt[y] = (e,nxt[y][1]+c)
        h[n+1] = nxt
    check(set(h[b]) == set(h[b+p]) == set(states), "all states must be present")
    check(all(h[b][x][0]+q == h[b+p][x][0] for x in states), "distance translation")
    early = []
    for n in range(1+p,b+1,p):
        finite = [x for x in h[n] if needed(x) == 0]
        best = min(h[n][x][0] for x in finite)
        end = {x for x in finite if h[n][x][0] == best}
        count = sum(h[n][x][1] for x in end)
        expected_count = 13 if m==5 and n==6 else 8 if m==5 else 2
        check((best,count) == (q*((n-1)//p)+2,expected_count), ("base case",m,n))
        if n < b:
            early.append((n,best,count))

    # Phase i is length b+i modulo p. Phase 0 includes the targets of
    # the transition at b+p-1. Use b+p for their costs when crossing the seam.
    active = {(0,x) for x in end}
    queue = deque(sorted(active))
    while queue:
        j,y = queue.popleft()
        i = (j-1) % p
        t = y[int(pair)]
        for x,(d,_) in h[b+i].items():
            if t & needed(x) != needed(x) or move(x,t) != y:
                continue
            if d+t.bit_count() != h[b+i+1][y][0]:
                continue
            if (i,x) not in active:
                active.add((i,x))
                queue.append((i,x))
    check(len(active)==support, "active support")
    zero = {x for i,x in active if i==0}
    check(zero==end, "additional active states at phase zero")
    marks = sorted((a,c,h[b][a,c][1]) for a,c in zero)
    check(marks==expected, "phase-zero certificate")
    check(all(h[b][x][1]==h[b+p][x][1] for x in zero), "fixed point")
    print(f"PASS {'pairs' if pair else 'front'} m={m}, {b}->{b+p} +{q}, "
          f"{len(states)} states, {len(active)} active, phase 0 {marks}, earlier {early}")
    return sorted((i,*x) for i,x in active)


if __name__ == '__main__':
    for pair,cases in [(False,FRONT),(True,PAIR)]:
        for case in cases:
            audit(pair,*case)

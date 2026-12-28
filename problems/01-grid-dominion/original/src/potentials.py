"""Build static cost/number bounds for a second proof.

The source of a certificate is immaterial. We explicitly check every local
inequality, every tie capacity, and the starting and terminal conditions.
In the Lean certificates a byte H=0 means an impossible state. All feasible
states have H>0 and 32+2*p*weight >= H+2*q*n. A state repeated j times
in the token list may attain equality at most j times at any given length.
"""
from .frontier import graph, tables, CASES
from collections import Counter
from dataclasses import dataclass
from itertools import chain
from .series import require
import json

BIAS = 32

@dataclass
class Bound:
    h: dict
    tokens: Counter

    def encode(self, width):
        return sum(h << (8*((x << width) + u)) for (x,u),h in self.h.items())

    def as_record(self):
        return [[x,u,h,self.tokens[x,u]] for (x,u),h in sorted(self.h.items())]


def static_bounds(m,p,q,k0):
    # The finitely sampled minima merely propose a potential.
    start = 8 if m == 5 else 2
    h = tables(m,p*(k0+1)+1)
    G = graph(m)
    raw = [{s:p*d-q*n for s,(d,c) in t.items()} for n,t in enumerate(h)]
    potentials = raw[:start] + [{s:min(v[s] for v in raw[start:] if s in v) for s in G}]
    last = potentials[-1]
    opt = 2*p-q
    def backward(a,b,R):
        return {s for s,val in a.items()
                if any(t in R and val+p*extra-q==b[t] for t,extra in G[s])}
    active = {s for s,v in last.items() if s[1]==0 and v==opt}
    while True:
        new = active | backward(last,last,active)
        if new == active:
            break
        active = new
    tokens = Counter({s:(4 if s in ((17,4),(4,0)) else 2) if m==5 else 1
                      for s in active})
    stages = [tokens]
    for n in range(start-1,-1,-1):
        active = backward(potentials[n],potentials[n+1],active)
        if m==5 and n==6:
            active.update(s for s,v in potentials[n].items() if s[1]==0 and v==opt)
        stages.insert(0,Counter({s:h[n][s][1] for s in active}))
    return [Bound({s:BIAS+2*v-int(s not in c) for s,v in values.items()},c)
            for values,c in zip(potentials,stages)]


def test_transition(m,p,q,src,dst):
    eq = Counter()
    for s,a in src.h.items():
        for t,w in graph(m)[s]:
            require(t in dst.h, ("missing state",s,t))
            gap = a+2*p*w - 2*q - dst.h[t]
            require(gap >= 0, ("lower bound",s,t,gap))
            if gap == 0:
                eq[t] += src.tokens[s]
    require(eq <= dst.tokens, ("capacity",eq-dst.tokens))


def test_terminal(m,p,q,pot,count):
    threshold = BIAS+2*(2*p-q)
    cells = {s:a for s,a in pot.h.items() if s[1]==0}
    require(min(cells.values()) == threshold, "terminal cost")
    require(sum(pot.tokens[s] for s,a in cells.items() if a==threshold)==count,
            "terminal capacity")


def verified(m,p,q,k0):
    stages = static_bounds(m,p,q,k0)
    require(stages[0]==Bound({(0,0):BIAS},Counter({(0,0):1})), "initial")
    for s in stages:
        require(all(0<h<256 for h in s.h.values()), "byte size")
        require(set(s.tokens)<=set(s.h), "bad tokens")
    for x,y in zip(stages,stages[1:]+[stages[-1]]):
        test_transition(m,p,q,x,y)
    test_terminal(m,p,q,stages[-1],8 if m==5 else 2)
    if m==5:
        test_terminal(m,p,q,stages[6],13)
    return stages


if __name__ == "__main__":
    print(json.dumps({m:[s.as_record() for s in verified(m,p,q,k0)]
                      for m,p,q,k0 in CASES}, separators=(",",":")))

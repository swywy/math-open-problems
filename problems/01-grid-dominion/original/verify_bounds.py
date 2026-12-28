"""Independent audit of the lower bounds and equality capacities (Python 3.10+).

The only file input is data/potentials.json. The checker represents a column
by a frozenset of row numbers, uses no frontier code, and never optimizes.
A success proves upper bounds on the number of words of the claimed sizes.
For matching lower bounds see the explicit blocks and formal/Blocks.lean.
"""
import json
from collections import Counter
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def audit(m, p, q, last, rows):
    require(len(rows) == last+1, "layer count")
    alphabet = [frozenset(i for i in range(m) if (n // 2**i) % 2)
                for n in range(2**m)]
    all_rows, empty = alphabet[-1], alphabet[0]
    left = {x: frozenset(i for i in all_rows if all(abs(i-j)>1 for j in x))
            for x in alphabet}
    layers = []
    for i,layer in enumerate(rows):
        data = {}
        for x,u,h,c in layer:
            require(all(type(a) is int for a in (x,u,h,c)), "integer fields")
            require(0 <= x < 2**m and 0 <= u < 2**m, "off grid")
            s = alphabet[x], alphabet[u]
            require(s not in data and s[1] <= left[s[0]], ("bad key",i,s))
            require(1 <= h <= 255 and c >= 0, ("bad label",i,s))
            data[s] = h,c
        layers.append(data)
    require(layers[0] == {(empty,empty):(32,1)}, "empty word")
    needed = 32 + 2*(2*p-q)
    edges = 0
    for i,src in enumerate(layers):
        dst = layers[min(i+1,last)]
        used = Counter()
        for (x,u),(h,c) in src.items():
            for y in alphabet:
                if not u <= y:
                    continue
                t = y, left[y]-x
                edges += 1
                require(t in dst, ("excluded successor",i,t))
                bound = h+2*p*len(y)-2*q
                require(bound >= dst[t][0], ("bad step",i,x,u,t))
                if bound == dst[t][0]:
                    used[t] += c
        for t,capacity in used.items():
            require(capacity <= dst[t][1], ("short capacity",i,t))
        if i == last or (m == 5 and i == 6):
            limit = 13 if i != last else 8 if m == 5 else 2
            ends = [v for (x,u),v in src.items() if not u]
            require(ends and min(h for h,c in ends) >= needed, "terminal potential")
            require(sum(c for h,c in ends if h == needed) <= limit, "end capacity")
    final = list(layers[-1].values())
    print(f"PASS width {m}, {len(layers)} layers including loop, {edges} edges, "
          f"{sum(c>0 for h,c in final)} marked states, {sum(c for h,c in final)} marks")


if __name__ == "__main__":
    data = json.loads((Path(__file__).resolve().parent/"data"/"potentials.json").read_text())
    require(set(data) == {"5","6","7"}, "widths")
    for case in [(5,5,6,8),(6,7,10,2),(7,3,5,2)]:
        audit(*case,data[str(case[0])])

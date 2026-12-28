#!/usr/bin/env python3
"""Independent finite proof checker for Su et al., Conjecture 1.

No imported code or stored certificates. Index a*R+b means the last two
chosen columns are a,b. A step proves coverage of b, leaving the new column
unchecked. Thus adding an empty column is the final test. Counts stay exact
until the two snapshots are compared. Run with Python 3.10+.
"""


def best(x, y):
    if x is None or (y is not None and y[0] < x[0]):
        return y
    if y is None or x[0] < y[0]:
        return x
    return x[0], x[1] + y[1]


def step(m, table):
    r = 2**m
    out = []
    for b in range(r):
        # All rows that column b fails to cover vertically.
        need = sum(2**i for i in range(m)
                   if not any(b & 2**j for j in range(max(0,i-1), min(m,i+2))))
        opt = table[b::r]
        # opt[S] becomes the best over a containing S. At each bit the
        # two families being merged are disjoint (bit absent vs present).
        for i in range(m):
            bit = 2**i
            for s in range(r):
                if not (s & bit):
                    opt[s] = best(opt[s], opt[s + bit])
        for c in range(r):
            y = opt[need & ~c]
            out.append(None if y is None else (y[0] + c.bit_count(), y[1]))
    return out


def close(m, table):
    ans = None
    for pair in table[::2**m]:  # last column forced to be empty
        ans = best(ans, pair)
    return ans


def snapshot(table, shift):
    return [None if z is None else (z[0]+shift, min(14,z[1])) for z in table]


def verify(m, p, q, k0, count):
    r = 2**m
    # n=1, with a zero ghost column on the left, no constraint yet.
    table = [(x.bit_count(), 1) for x in range(r)] + [None]*(r*r-r)
    b = p*k0+1
    for n in range(1, b+p+1):
        table = step(m, table)  # pair table for n+1
        if n >= p+1 and (n-1) % p == 0:
            k = (n-1)//p
            expected = (q*k+2, 13 if m == 5 and k == 1 else count)
            got = close(m, table)
            if got != expected:
                raise ValueError((m, n, expected, got))
            print(f"m={m}, n={n:2}, minimum={got[0]:2}, count={got[1]}")
        if n == b:
            ref = snapshot(table, q)
    if ref != snapshot(table, 0):
        raise ValueError(f"full-table translation failed at width {m}")
    print(f"PASS width {m}: all {r*r} entries, A[{b+1}] + {q} -> A[{b+p+1}]")


if __name__ == "__main__":
    verify(5, 5, 6, 4, 8)
    verify(6, 7, 10, 3, 2)
    verify(7, 3, 5, 8, 2)

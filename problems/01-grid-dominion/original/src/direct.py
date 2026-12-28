"""Small-instance reference solver, no columns or DP states.

Branch on a vertex requiring domination. A branch fixes which candidate
covering that vertex is the first (lowest numbered) included one. Reject
branches only by impossibility, or by valid lower bounds on additional size.
"""
from itertools import count


def neighborhoods(m,n):
    if min(m,n)<1:
        raise ValueError("positive dimensions required")
    rows = [(i,j) for i in range(m) for j in range(n)]
    return [sum(1<<k for k,(a,b) in enumerate(rows) if abs(a-i)+abs(b-j)<=1)
            for i,j in rows]


def bits(mask):
    while mask:
        vertex = mask & -mask
        yield vertex.bit_length()-1
        mask -= vertex


def direct(m,n):
    """Return all optimal sets in column notation, for small rectangles."""
    nb = neighborhoods(m,n)
    universe = (1 << (m*n))-1

    def search(left, pending, free, selected):
        if not pending:
            yield tuple(sum((selected >> (i*n+j) & 1) << i for i in range(m))
                        for j in range(n))
            return
        if left == 0 or pending.bit_count() > 5*left:
            return
        choices = sorted((nb[v] & free for v in bits(pending)), key=int.bit_count)
        if not choices[0]:
            return
        # Pairwise disjoint lists of candidates require distinct new vertices.
        used = lower = 0
        for c in choices:
            if not (c & used):
                lower += 1
                if lower > left:
                    return
                used |= c
        for u in bits(choices[0]):
            free &= ~(1<<u)
            yield from search(left-1,pending & ~nb[u],free,selected | (1<<u))

    for k in count((m*n+4)//5):
        found = list(search(k,universe,universe,0))
        if found:
            return found


if __name__ == "__main__":
    from .blocks import display
    for a,b in ((5,6),(6,8),(7,4),(7,7),(5,11)):
        words = direct(a,b)
        print(f"{a} x {b}, γ={sum(c.bit_count() for c in words[0])}, ζ={len(words)}")
        for w in sorted(words):
            print(display(w))

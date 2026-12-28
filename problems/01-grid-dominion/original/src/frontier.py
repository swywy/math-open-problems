"""Exact minimum domination and multiplicities on a fixed-width grid.

The state is (chosen rows of last column, still uncovered rows of last column).
Earlier columns are required to be covered. We never reduce by symmetry.
The initial state (0,0) is the empty strip. Python >= 3.10. Standard library.
"""
from functools import lru_cache
from typing import Iterator

State = tuple[int, int]
Score = tuple[int, int]
Table = dict[State, Score]

# m, period p, increment q, first k in the periodic part used for the proof
CASES = ((5, 5, 6, 4), (6, 7, 10, 3), (7, 3, 5, 8))


def vertical(m: int, mask: int) -> int:
    return (mask | (mask << 1) | (mask >> 1)) & ((1 << m) - 1)


def subsets(mask: int) -> Iterator[int]:
    """Submasks in decreasing order, with 0 included."""
    sub = mask
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & mask


@lru_cache(None)
def graph(m: int) -> dict[State, tuple[tuple[State, int], ...]]:
    if m < 1:
        raise ValueError("width must be positive")
    all_rows = (1 << m) - 1
    spaces = [all_rows ^ vertical(m, x) for x in range(1 << m)]
    result = {}
    for x, space in enumerate(spaces):
        for u in subsets(space):
            out = []
            for extra in subsets(all_rows ^ u):
                y = extra | u
                out.append(((y, spaces[y] & ~x), y.bit_count()))
            result[x, u] = tuple(out)
    return result


def advance(m: int, table: Table, cap: int | None = None) -> Table:
    if cap is not None and cap < 1:
        raise ValueError("cap must be positive")
    edges = graph(m)
    out = {}
    for state, (weight, count) in table.items():
        for dest, extra in edges[state]:
            candidate = weight + extra
            old = out.get(dest)
            if old is not None and old[0] < candidate:
                continue
            ways = count if old is None or old[0] > candidate else count + old[1]
            out[dest] = candidate, ways if cap is None else min(cap, ways)
    return out


def finish(table: Table, cap: int | None = None) -> Score:
    feasible = [(d, c) for (_, u), (d, c) in table.items() if u == 0]
    best = min(d for d, c in feasible)
    ways = sum(c for d, c in feasible if d == best)
    return best, ways if cap is None else min(cap, ways)


def tables(m: int, length: int, cap: int | None = None) -> list[Table]:
    """Tables at lengths 0 through length inclusive."""
    if m <= 0 or length < 0:
        raise ValueError("positive width and nonnegative length required")
    hist = [{(0, 0): (0, 1)}]
    for _ in range(length):
        hist.append(advance(m, hist[-1], cap))
    return hist


def extract_words(m: int, hist: list[Table], length: int) -> Iterator[tuple[int, ...]]:
    """Backtrack through minimum-weight transitions, for small answer sets."""
    targets = [(s, d) for s, (d, _) in hist[length].items() if s[1] == 0]
    optimum = min(d for _, d in targets)
    def prefixes(n, target):
        if n == 0:
            yield ()
            return
        y, v = target
        space = ((1 << m) - 1) ^ vertical(m, y)
        prev_cost = hist[n][target][0] - y.bit_count()
        for (x, u), (d, _) in hist[n - 1].items():
            if d == prev_cost and (u & ~y) == 0 and (space & ~x) == v:
                for w in prefixes(n - 1, (x, u)):
                    yield w + (y,)
    for s, d in targets:
        if d == optimum:
            yield from prefixes(length, s)


def checked_case(m: int, p: int, q: int, k0: int) -> dict:
    b = k0*p + 1
    cap = 14
    h = tables(m, b + p, cap)
    edges = graph(m)
    if set(h[b]) != set(edges):
        raise ValueError("snapshot misses admissible states")
    if {s: (d+q, c) for s, (d, c) in h[b].items()} != h[b+p]:
        raise ValueError("full-table identity failed")
    base = []
    for k in range(1, k0+2):
        n = p*k+1
        d,c = finish(h[n], cap)
        expected = (q*k+2, 13 if m == 5 and k == 1 else 8 if m == 5 else 2)
        if (d,c) != expected or c >= cap:
            raise ValueError(f"incorrect terminal entry {(m,n,d,c)}")
        base.append([k,n,d,c])
    return {
        "width": m, "period": p, "increase": q, "cap": cap,
        "states": len(edges), "arcs": sum(map(len, edges.values())),
        "b": b, "base_k_n_min_count": base,
        "columns": ["x","u","cost_at_b","count_at_b_capped","cost_at_b_plus_p",
                    "count_at_b_plus_p_capped"],
        "rows": [[x,u,*h[b][x,u],*h[b+p][x,u]] for x,u in sorted(edges)]
    }


if __name__ == "__main__":
    import json
    for case in CASES:
        result = checked_case(*case)
        print(json.dumps(result, separators=(",",":")))

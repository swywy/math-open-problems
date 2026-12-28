"""Explicit construction of ALL minimizers in the three progressions.

Column symbols use 1-based row labels. For example 13 is a double selection,
in rows 1 and 3. Internally a word is an ordered tuple of column masks.
"""
from itertools import product


def parse(text: str) -> tuple[int, ...]:
    return tuple(sum(1 << (int(i)-1) for i in token) for token in text.split())


def display(word: tuple[int, ...]) -> str:
    return " ".join("".join(str(1+i) for i in range(x.bit_length()) if x >> i & 1)
                    or "-" for x in word)


BLOCK = {5: parse("13 5 2 4 1 35"),
         6: parse("24 6 13 5 2 46 1 35"),
         7: parse("35 17 4 26")}

EXTRA = tuple(map(parse, (
    "3 15 3 1 45 2", "2 45 1 3 15 3",
    "3 15 3 5 12 4", "4 12 5 3 15 3",
    "3 15 3 3 15 3",
)))


def dominated(m: int, word: tuple[int, ...]) -> bool:
    """Definition on vertex coordinates, independent of boundary tables."""
    if m < 1 or any(x < 0 or x >= 2**m for x in word):
        return False
    chosen = {(i,j) for j,x in enumerate(word) for i in range(m) if x & 2**i}
    return all(any((i+u, j+v) in chosen for u,v in
                   ((0,0), (1,0), (-1,0), (0,1), (0,-1)))
               for i in range(m) for j in range(len(word)))


def unit(m: int, backward: bool, left: bool = False,
         right: bool = False) -> tuple[int, ...]:
    if m not in BLOCK or (m != 5 and (left or right)):
        raise ValueError("end switches are available only at width 5")
    word = BLOCK[m][::-1] if backward else BLOCK[m]
    if left:
        word = parse("3 15") + word[2:]
    if right:
        word = word[:-2] + parse("15 3")
    return word


def solutions(m: int, k: int) -> list[tuple[int, ...]]:
    if k < 1 or m not in BLOCK:
        raise ValueError("expected m in {5,6,7} and k>=1")
    out = []
    switches = (False, True) if m == 5 else (False,)
    for backward,left,right in product((False, True), switches, switches):
        word = []
        for j in range(k):
            piece = unit(m, backward ^ bool(j % 2), left and j == 0, right and j == k-1)
            if word and word[-1] != piece[0]:
                raise ValueError("inconsistent shared column")
            word.extend(piece[1:] if word else piece)
        out.append(tuple(word))
    if m == 5 and k == 1:
        out.extend(EXTRA)
    return out


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description="Enumerate all conjecture-1 minimizers")
    cli.add_argument("width", type=int, choices=tuple(BLOCK))
    cli.add_argument("k", type=int)
    args = cli.parse_args()
    words = solutions(args.width, args.k)
    if not all(dominated(args.width, w) for w in words) or len(set(words)) != len(words):
        raise ValueError("bad construction")
    for w in words:
        print(display(w))

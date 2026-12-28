"""Audit the full rational-function extension with uncompressed pair states.

Uses only the Python standard library, verify.py, and the claimed series.json.
Neither the frontier implementation nor its polynomial routines are imported.
"""
import json
from pathlib import Path
from fractions import Fraction
from verify import close, step


def check(condition, where):
    if not condition:
        raise ValueError(where)


def coprime(f,g):
    """Euclidean algorithm using leading coefficients first."""
    u,v = [list(map(Fraction,reversed(a))) for a in (f,g)]
    while len(v) > 0:
        while len(u) >= len(v):
            t = u[0] / v[0]
            for i in range(len(v)):
                u[i] -= t*v[i]
            while u and u[0] == 0:
                u.pop(0)
        u,v = v,u
    return len(u)==1


def multiply(f,g):
    return [sum(a*b for i,a in enumerate(f) for j,b in enumerate(g) if i+j==k)
            for k in range(len(f)+len(g)-1)]


def audit(record):
    m,p,q,b,d = (record[k] for k in ("width","step","increase","start","annihilator"))
    check((m,p,q,b) in ((5,5,6,29),(6,7,10,27),(7,3,5,36)), "parameters")
    s = len(d)-1
    stop = b+p*s
    check(d[0]==1 and d[-1] != 0 and record["last"] == stop, "bad recurrence")
    size = 2**m
    a = [(c.bit_count(),1) for c in range(size)] + [None]*(size**2-size)
    values, saved = [], []
    for n in range(1,stop+1):
        a = step(m,a)
        values.append(close(m,a)[1])
        if n >= b and (n-b)%p == 0:
            saved.append(a)
    check(len(saved)==s+1,"incorrect number of snapshots")
    # Each pair is feasible at these lengths. The last column is pending.
    for idx in range(size**2):
        column = [t[idx] for t in saved]
        check(None not in column, ("support", m, idx))
        check(column[0][0]+q==column[1][0], ("cost", m, idx))
        check(sum(x*y[1] for x,y in zip(d,reversed(column)))==0, ("count",m,idx))
    check([r["r"] for r in record["residues"]]==list(range(1,p+1)), "residues")
    for row in record["residues"]:
        r,u,v = row["r"],row["numerator"],row["denominator"]
        check(u and v[0]==1 and v[-1] and u[-1] and coprime(u,v), ("gcd",m,r))
        raw = values[r-1:stop-1:p]
        check(raw == row["initial"], ("initial",m,r))
        # The vector identity proves all remaining coefficients are zero.
        full_num = multiply(raw,d)[:len(raw)]
        while full_num and not full_num[-1]:
            full_num.pop()
        check(multiply(full_num,v)==multiply(u,d), ("rational function",m,r))
    print(f"PASS width {m}, {size**2} exact pair identities, {p} reduced functions")


if __name__ == "__main__":
    file = Path(__file__).resolve().parent / "data" / "series.json"
    records = json.loads(file.read_text(encoding="utf-8"))
    check([r['width'] for r in records]==[5,6,7],"widths")
    for record in records:
        audit(record)

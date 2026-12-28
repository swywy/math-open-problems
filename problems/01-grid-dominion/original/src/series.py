"""Full-vector certificates and rational generating functions for widths 5..7.

The order below is important. No scalar fitting is used in this checker.
First check translation of EVERY distance. Then check a linear relation on
the WHOLE vector of exact counts. Periodic tight-edge maps propagate it.
Finally recover the initial polynomial for each residue and cancel its gcd.
All polynomials have coefficients in ascending order, with rational arithmetic.
"""
from fractions import Fraction
from functools import reduce
from math import factorial
from typing import Sequence
from .frontier import tables, finish, graph

A = (1, -1)
B = (1, 1)
Q = (1, 0, -2, -1, 0, -2)
# width: (step, increase, vector relation starts here, factors of denominator)
CASES = {5:(5,6,29,[A]*5), 6:(7,10,27,[A]*5), 7:(3,5,36,[A]*3+[B]*2+[Q]*3)}


def require(p, reason):
    if not p:
        raise ValueError(reason)


def trim(p: Sequence) -> list:
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return trim(out)


def divmod_poly(a, b):
    u = trim([Fraction(x) for x in a])
    v = trim([Fraction(x) for x in b])
    if not v:
        raise ZeroDivisionError("zero polynomial")
    quotient = [0] * (len(u) - len(v) + 1)
    while len(u) >= len(v):
        k = len(u)-len(v)
        coeff = u[-1]/v[-1]
        quotient[k] = coeff
        for j,bj in enumerate(v):
            u[k+j] -= coeff*bj
        u = trim(u)
    return trim(quotient),u


def integral(p):
    result = [int(x) for x in p]
    require(result == list(p), "nonintegral coefficient after normalization")
    return result


def reduced(num, den):
    """Reduce over Q and normalize denominator to have constant term 1."""
    a, b = trim(num), trim(den)
    while b:
        a, b = b, divmod_poly(a,b)[1]
    u, r1 = divmod_poly(num,a)
    v, r2 = divmod_poly(den,a)
    require(not r1 and not r2 and v[0], "invalid polynomial gcd")
    u = integral([t/v[0] for t in u])
    v = integral([t/v[0] for t in v])
    require(mul(u,den)==mul(v,num), "fraction changed during reduction")
    return u,v


def expand(num, den, terms):
    if not den or den[0] != 1:
        raise ValueError("expected a denominator with constant term 1")
    cf = []
    for k in range(terms):
        cf.append((num[k] if k < len(num) else 0)
                  - sum(den[j]*cf[k-j] for j in range(1,min(k+1,len(den)))))
    return cf


def check_relation(m, h, p, q, b, denominator):
    """One comparison for costs, one homogeneous relation for exact counts."""
    d = len(denominator)-1
    require(denominator[0] == 1 and denominator[-1], "bad order")
    support = set(graph(m))
    for i in range(d+1):
        require(set(h[b+i*p]) == support, f"bad support at {b+i*p}")
    for state in sorted(support):
        require(h[b+p][state][0] == h[b][state][0] + q,
                f"distance mismatch at {m}, {state}")
        v = sum(c*h[b+(d-j)*p][state][1] for j,c in enumerate(denominator))
        require(v == 0, f"nonzero residual {v} at {m}, {state}")


def verify(m):
    p,q,b,factors = CASES[m]
    den = reduce(mul, factors, [1])
    last = b + p*(len(den)-1)
    h = tables(m, last)
    check_relation(m, h, p, q, b, den)
    values = [finish(v) for v in h]
    details = []
    for r in range(1,p+1):
        # F_r(x) = sum_{j>=0} zeta(m,r+pj) x^j.
        # Coefficients of den*F_r for r+pj >= last vanish by the vector proof.
        cf = [v[1] for v in values[r:last:p]]
        num = trim(mul(den,cf)[:len(cf)])
        u,v = reduced(num,den)
        require(expand(u,v,len(cf))==cf, "initial coefficients disagree")
        f = dict(r=r, numerator=u, denominator=v, initial=cf)
        if m in (5,6) or r == 1:
            d = len(v)-1
            require(v == reduce(mul,[A]*d,[1]) and d > 0, "wrong polynomial form")
            require(sum(u)>0, "leading coefficient is not positive")
            f.update(degree=d-1, leading=str(Fraction(sum(u),factorial(d-1))))
        else:
            factors = [A,A,Q] if r == 2 else [A,A,A,B,Q,Q]
            require(v == reduce(mul,factors,[1]), "wrong exponential form")
            f["dominant_pole_order"] = r-1
        details.append(f)
    return dict(width=m,step=p,increase=q,start=b,last=last,
                support_size=len(graph(m)),annihilator=den,residues=details)


if __name__ == "__main__":
    import json
    print(json.dumps([verify(m) for m in CASES],indent=2))

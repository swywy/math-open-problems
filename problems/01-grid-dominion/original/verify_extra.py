"""Audit the structural appendix and the numerical constants with rational bounds."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import json

from src import structure, series_lean


def require(ok, note):
    if not ok:
        raise ValueError(note)


def product(a,b):
    values = [x*y for x in a for y in b]
    return min(values),max(values)


def evaluate(coeffs, interval):
    lo = hi = F(0)
    for c in reversed(coeffs):
        lo,hi=product((lo,hi),interval)
        lo,hi=lo+c, hi+c
    return lo,hi


def invert(a):
    require(a[0] > 0,"division needs positive lower bound")
    return 1/a[1],1/a[0]


def bounds(row2,row3):
    """Q(0)>0>Q(1), strictly decreasing on (0,1) by its derivative."""
    a,b = F(0),F(1)
    for i in range(90):
        x = (a+b)/2
        if 1 - 2*x**2 - x**3 - 2*x**5 > 0:
            a = x
        else:
            b = x
    rho = a,b
    q = [1,0,-2,-1,0,-2]
    require(evaluate(q,(a,a))[0] > 0 > evaluate(q,(b,b))[1], 'root not bracketed')
    m = (1-b,1-a)
    ss = product(m,m)
    v = evaluate([0,0,4,3,0,10],rho) # -rho Q'(rho)
    den2 = product(ss,v)
    den3 = product(product(product(ss,m),(1+a,1+b)),product(v,v))
    c2 = product(evaluate(row2,rho),invert(den2))
    c3 = product(evaluate(row3,rho),invert(den3))
    require(min(c2+c3) > 0,'bad leading constants')
    return {'rho':rho,'lambda':invert(rho),'C2':c2,'C3':c3}


def check():
    root=Path(__file__).resolve().parent
    records=json.loads((root/'data/series.json').read_text())
    require(series_lean.render(records)==(root/'formal/Functions.lean').read_text(encoding='utf-8'),
            'Lean rows disagree with formula file')
    print('PASS all 15 Lean rows match data/series.json')
    actual=[structure.analyze(m) for m in (5,6,7)]
    require(actual==json.loads((root/'data/structure.json').read_text()),'graph records')
    for a in actual:
        print(f"PASS width {a['width']}, {a['vertices']} vertices, {a['arcs']} arcs, "
              f"cyclic SCCs {a['cyclic_SCCs']}")
    h=actual[2]['excursions']
    require(len(h['A'])+len(h['B'])==7 and len(h['a'])+len(h['b'])==7,'first hits')
    require([a['max_branching_chain'] for a in actual[2]['profiles']]==[0,1,2],
            'residue chains')
    print('PASS 7 first-hit paths from representatives and 7 reflected paths')
    rows = records[2]['residues']
    limits=bounds(rows[1]['numerator'], rows[2]['numerator'])
    for name,(a,b) in limits.items():
        scale=10**15
        x,y=(a*scale).__floor__(),(b*scale).__ceil__()
        require(0 < y-x <= 2, name+' interval too wide')
        with localcontext() as ctx:
            ctx.prec=24
            print(f"PASS {Decimal(x)/scale} < {name} < {Decimal(y)/scale}")


if __name__=='__main__':
    check()

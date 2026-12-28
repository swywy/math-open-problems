"""Generate the self-checking Lean assertions for all 15 generating functions."""
from pathlib import Path
import sys
from .series import verify

def array(line):
    return '[' + ', '.join(map(str,line)) + ']'


def render(records):
    out = ['import Audit', '',
           '/-! Emitted by src/series_lean.py. Each row stores its residue, then',
           'numerator and denominator coefficients in increasing degree.',
           'The closed Boolean checks, unlike the main proof in Proof.lean,',
           'use native_decide. No external certificate is loaded by Lean. -/',
           'namespace Grid.Exact','']
    for rec in records:
        m,p,q,b = [rec[t] for t in ('width','step','increase','start')]
        l = rec['annihilator']
        if l[0]!=1:
            raise ValueError('nonmonic recurrence')
        u,d = (b+p-1)//p,len(l)-1
        limit = b+p*d
        rows = []
        for t in rec['residues']:
            a,v,r = t['numerator'], t['denominator'],t['r']
            if len(a)>u+len(v):
                raise ValueError("forcing needs a longer starting window")
            limit = max(limit,r+p*(u+len(v)+d))
            rows.append(f'⟨{r}, {array(a)}, {array(v)}⟩')
        out += [f'def rows{m} : List Formula :=', '  ['+',\n   '.join(rows)+']','',
                f'theorem numeric{m} : certificate {m} {p} {q} {b} {limit} {u}',
                f'    {array(l[1:])} rows{m} = true := by native_decide','',
                f'theorem functions{m} : AllSeries {m} {p} rows{m} := checked numeric{m}',
                f'#print axioms functions{m}','']
    out.extend(['theorem fifteen : AllSeries 5 5 rows5 ∧ AllSeries 6 7 rows6 ∧ AllSeries 7 3 rows7 :=',
                '  ⟨functions5, functions6, functions7⟩','', '#print axioms fifteen','',
                'end Grid.Exact',''])
    return '\n'.join(out)


if __name__ == '__main__':
    file = Path(__file__).resolve().parents[1] / 'formal' / 'Functions.lean'
    source = render([verify(m) for m in (5,6,7)])
    if sys.argv[1:] == ['--write']:
        file.write_text(source, encoding='utf-8')
    elif file.read_text(encoding='utf-8') != source:
        raise ValueError('series theorem source is stale')
    print('OK Functions.lean')

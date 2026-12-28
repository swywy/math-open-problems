"""Supplementary tests for the all-length and graph-structure appendices."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
from fractions import Fraction as F
import unittest

import verify_extra as audit
from src import series, structure


ROOT = Path(__file__).resolve().parents[1]


class Supplement(unittest.TestCase):
    def test_coefficients_and_component_audit(self):
        with redirect_stdout(io.StringIO()):
            audit.check()

    def test_first_returns(self):
        g,_ = structure.tight_graph(7,3,5,36)
        parts,which,_ = structure.scc(g)
        branches = [v for v in parts if len(v)==46]
        self.assertEqual(len(branches),3)
        for nodes in branches:
            sub = {v:[w for w in g[v] if which[w]==which[v]] for v in nodes}
            _,docs = structure.excursions(sub)
            self.assertCountEqual([name for name,path in docs['A']],['a','a','B','B'])
            self.assertCountEqual([name for name,path in docs['B']],['A','A','b'])
            sub[nodes[0]].clear()
            with self.assertRaises(ValueError):
                structure.excursions(sub)

    def test_positive_rate_brackets(self):
        r = json.loads((ROOT/'data'/'series.json').read_text())[2]['residues']
        intervals=audit.bounds(r[1]['numerator'],r[2]['numerator'])
        for name,lo,hi in [('rho','0.58018','0.58019'),('lambda','1.72359','1.72360'),
                           ('C2','11.35225','11.35226'),('C3','57.96836','57.96837')]:
            a,b=intervals[name]
            self.assertTrue(F(lo)<a<b<F(hi))
        with self.assertRaises(ValueError):
            audit.bounds([-1],r[2]['numerator'])
        self.assertEqual(series.Q,(1,0,-2,-1,0,-2))

if __name__=='__main__':
    unittest.main()

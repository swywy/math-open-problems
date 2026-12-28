"""Exercise the production certificates and the independent auditors."""
import copy
import io
import json
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import verify_active
import verify_bounds
from src import blocks, frontier, lean_data, potentials

ROOT = Path(__file__).resolve().parents[1]


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.certs = json.loads((ROOT/"data"/"potentials.json").read_text())

    def test_recover_lean_bytes(self):
        for case in frontier.CASES:
            m = case[0]
            bounds = potentials.verified(*case)
            self.assertEqual([v.as_record() for v in bounds],self.certs[str(m)])
            for b in bounds:
                k = b.encode(m)
                for x in range(2**m):
                    for u in range(2**m):
                        self.assertEqual((k >> (8*(x*2**m+u))) % 256,b.h.get((x,u),0))
            self.assertEqual(lean_data.render(case),
                             (ROOT/"formal"/f"Numbers{m}.lean").read_text(encoding="utf-8"))

    def test_all_bounds(self):
        for m,p,q,r in [(5,5,6,8),(6,7,10,2),(7,3,5,2)]:
            with redirect_stdout(io.StringIO()):
                verify_bounds.audit(m,p,q,r,self.certs[str(m)])

    def test_corrupted_bounds(self):
        def change(data, layer, key, slot, value):
            rec = next(z for z in data[layer] if z[:2] == key)
            rec[slot] = value
        for layer,key,slot,value in [(0,[0,0],2,31),(1,[0,31],2,255),
                                     (8,[4,0],3,3),(8,[4,0],3,5),(6,[4,0],3,0)]:
            x = copy.deepcopy(self.certs["5"])
            change(x,layer,key,slot,value)
            with self.subTest(layer=layer,key=key,slot=slot,value=value),self.assertRaises(ValueError):
                verify_bounds.audit(5,5,6,8,x)
        for edit in ("remove","duplicate"):
            x = copy.deepcopy(self.certs["5"])
            if edit=="remove":
                x[1].pop()
            else:
                x[1].append(x[1][0])
            with self.subTest(edit=edit),self.assertRaises(ValueError):
                verify_bounds.audit(5,5,6,8,x)

    def test_fixed_points_and_merger(self):
        with redirect_stdout(io.StringIO()):
            a = verify_active.audit(False,*verify_active.FRONT[0])
            b = verify_active.audit(True,*verify_active.PAIR[0])
        self.assertEqual((len(a),len(b)),(12,13))
        mapped = [(i,s,31 ^ (frontier.vertical(5,s) | x)) for i,x,s in b]
        self.assertEqual(sorted(set(mapped)),a)
        self.assertEqual(mapped.count((4,17,4)),2)
        wrong = copy.deepcopy(verify_active.FRONT[0])
        wrong[-1][0] = (4,0,3)
        with self.assertRaises(ValueError):
            verify_active.audit(False,*wrong)

    def test_corner_cases_and_seams(self):
        for m,p,q,_ in frontier.CASES:
            for k in (1,2,3,10,35):
                solutions = blocks.solutions(m,k)
                self.assertEqual(len(solutions), 13 if m==5 and k==1 else 8 if m==5 else 2)
                self.assertEqual(len(solutions),len(set(solutions)))
                for word in solutions:
                    self.assertEqual(len(word),p*k+1)
                    self.assertEqual(sum(a.bit_count() for a in word),q*k+2)
                    self.assertTrue(blocks.dominated(m,word))
                    for i in range(1,k):
                        self.assertEqual(word[p*i].bit_count(),2)
                    for i in range(k):
                        self.assertTrue(blocks.dominated(m,word[p*i:p*(i+1)+1]))
                    reflected = tuple(int(f"{x:0{m}b}"[::-1],2) for x in word)
                    self.assertIn(reflected,solutions)
                self.assertCountEqual(solutions, [w[::-1] for w in solutions])

    def test_core_imports(self):
        checked = set()
        def visit(name):
            if name in checked or name == 'Std':
                return
            checked.add(name)
            text = (ROOT/"formal"/(name+".lean")).read_text(encoding="utf-8")
            for line in text.splitlines():
                if line.startswith('import '):
                    visit(line.split()[1])
            self.assertNotIn('by native_decide',text)
            self.assertNotIn('Lean.ofReduceBool',text)
            self.assertNotIn('sorry',text)
        visit("Coordinates")
        self.assertEqual(len(checked),15)
        self.assertNotIn('Certificates',checked)


if __name__ == "__main__":
    unittest.main()

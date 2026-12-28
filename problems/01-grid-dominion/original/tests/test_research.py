"""Tests use labelled vertices. No imaginary boundary row/column can be chosen."""
import copy
import json
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

import verify
import verify_series
from src import blocks, direct, frontier, series

DATA = Path(__file__).resolve().parents[1] / "data"


def exhaustive(m,n):
    """Visit every subset, testing its closed neighborhood union."""
    neighborhoods = direct.neighborhoods(m,n)
    all_vertices = (1 << (m*n))-1
    minimum, count = m*n+1, 0
    for mask in range(1 << (m*n)):
        union = 0
        for v in direct.bits(mask):
            union |= neighborhoods[v]
        if union == all_vertices:
            w = mask.bit_count()
            if w < minimum:
                minimum, count = w, 0
            if w == minimum:
                count += 1
    return minimum,count


class GridProof(unittest.TestCase):
    def test_every_subset(self):
        for m,n in [(a,b) for a in range(1,5) for b in range(1,5)] + [(5,3),(6,2),(7,2)]:
            with self.subTest(m=m,n=n):
                ref = exhaustive(m,n)
                self.assertEqual(frontier.finish(frontier.tables(m,n)[n]),ref)
                d = direct.direct(m,n)
                self.assertEqual(len(set(d)),len(d))
                self.assertEqual((sum(x.bit_count() for x in d[0]),len(d)),ref)

    def test_coordinate_boundaries(self):
        self.assertTrue(blocks.dominated(1,(1,)))
        self.assertFalse(blocks.dominated(1,(0,)))
        self.assertTrue(blocks.dominated(1,(0,1,0)))
        self.assertFalse(blocks.dominated(1,(1,0,0)))  # no wrap-around
        self.assertFalse(blocks.dominated(3,(1,)))
        self.assertTrue(blocks.dominated(3,(2,)))
        self.assertFalse(blocks.dominated(3,(8,)))    # illegal high bit
        self.assertFalse(blocks.dominated(1,(-1,)))
        self.assertEqual(frontier.finish(frontier.tables(3,0)[0]),(0,1))

    def test_full_enumeration_vs_published_small_values(self):
        # OEIS A350820, rows 5..7, first eight columns.
        rows = {5:[3,2,1,52,22,13,3,344], 6:[1,17,2,92,13,288,34,2],
                7:[8,2,11,2,3,34,2,34]}
        for m,counts in rows.items():
            self.assertEqual([frontier.finish(t)[1] for t in frontier.tables(m,8)[1:]],counts)

    def test_direct_search_all_words(self):
        for m,p,_,_ in frontier.CASES:
            for k in range(1,3 if m!=6 else 2):
                w = direct.direct(m,p*k+1)
                self.assertCountEqual(w,blocks.solutions(m,k))

    def test_pattern_completeness(self):
        for m,p,q,k0 in frontier.CASES:
            h = frontier.tables(m,p*(k0+2)+1)
            for k in range(1,k0+3):
                with self.subTest(width=m,k=k):
                    w = blocks.solutions(m,k)
                    self.assertEqual(len(set(w)),len(w))
                    self.assertCountEqual(w,frontier.extract_words(m,h,p*k+1))
                    for v in w:
                        self.assertTrue(blocks.dominated(m,v))
                        self.assertEqual(len(v),p*k+1)
                        self.assertEqual(sum(x.bit_count() for x in v),q*k+2)
                        self.assertIn(v[::-1],w)
                        self.assertEqual(blocks.parse(blocks.display(v)),v)

    def test_state_graph(self):
        for (m,_,_,_),size,arcs in zip(frontier.CASES,[99,239,577],[1699,7345,31755]):
            g = frontier.graph(m)
            self.assertEqual(len(g),size)
            self.assertEqual(sum(len(edges) for edges in g.values()),arcs)
            for (x,u),edges in g.items():
                dest = [s for s,k in edges]
                self.assertEqual(len(set(dest)),len(edges))
                self.assertEqual(len(edges),2**(m-u.bit_count()))
                self.assertTrue(all(y in g for y in dest))
                self.assertTrue(all(u & ~y == 0 for y,v in dest))

    def test_cap_commutes(self):
        for m in (1,3,5,6,7):
            raw = frontier.tables(m,12)
            for lim in (1,3,14):
                approx = frontier.tables(m,12,lim)
                for a,b in zip(raw,approx):
                    self.assertEqual({s:(d,min(c,lim)) for s,(d,c) in a.items()},b)
                    d,c = frontier.finish(a)
                    self.assertEqual(frontier.finish(b,lim),(d,min(c,lim)))

    def test_snapshots(self):
        stored = list(map(json.loads,(DATA/'tables.jsonl').read_text().splitlines()))
        self.assertEqual(stored,[frontier.checked_case(*case) for case in frontier.CASES])

    def test_impostors(self):
        with self.assertRaises(ValueError):
            frontier.checked_case(5,5,7,4)  # wrong cost shift
        with self.assertRaises(ValueError):
            frontier.checked_case(7,3,5,1)  # scalar data agree, whole table does not
        with self.assertRaises(ValueError), redirect_stdout(StringIO()):
            verify.verify(6,7,10,3,1)  # wrong terminal count
        a = frontier.tables(5,21)
        self.assertNotEqual(a[16],{s:(g-6,c) for s,(g,c) in a[21].items()})

    def test_series_direct_and_beyond_certificate(self):
        recorded = json.loads((DATA/'series.json').read_text())
        for data in recorded:
            m = data["width"]
            self.assertEqual(series.verify(m),data)
            h = frontier.tables(m,154)
            for row in data['residues']:
                exact = [frontier.finish(t)[1] for t in h[row['r']::data['step']]]
                self.assertEqual(exact,series.expand(row['numerator'],row['denominator'],len(exact)))

    def test_reject_modified_recurrence(self):
        rec = json.loads((DATA/'series.json').read_text())[0]
        for key in ("annihilator","numerator","denominator","initial"):
            wrong = copy.deepcopy(rec)
            arr = wrong[key] if key == "annihilator" else wrong["residues"][1][key]
            arr[-1] += 1
            with self.subTest(modified=key), self.assertRaises(ValueError):
                verify_series.audit(wrong)
        h = frontier.tables(5,54)
        s = (0,31)  # not a terminal state
        g,c = h[54][s]
        h[54][s] = g,c+1
        with self.assertRaises(ValueError):
            series.check_relation(5,h,5,6,29,rec['annihilator'])

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            frontier.tables(0,5)
        with self.assertRaises(ValueError):
            frontier.tables(6,-1)
        with self.assertRaises(ValueError):
            blocks.solutions(5,0)
        with self.assertRaises(ValueError):
            blocks.unit(6,False,left=True)


if __name__ == "__main__":
    unittest.main()

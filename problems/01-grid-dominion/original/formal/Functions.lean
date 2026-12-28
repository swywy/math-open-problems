import Audit

/-! Emitted by src/series_lean.py. Each row stores its residue, then
numerator and denominator coefficients in increasing degree.
The closed Boolean checks, unlike the main proof in Proof.lean,
use native_decide. No external certificate is loaded by Lean. -/
namespace Grid.Exact

def rows5 : List Formula :=
  [⟨1, [3, 10, -5], [1, -1]⟩,
   ⟨2, [2, -7, 2672, -7714, 9423, -4985, 1114, 198, -55], [1, -5, 10, -10, 5, -1]⟩,
   ⟨3, [1, 340, -457, 12, 513, -244, 51], [1, -4, 6, -4, 1]⟩,
   ⟨4, [52, 13, -102, 126, -10, -7], [1, -3, 3, -1]⟩,
   ⟨5, [22, 6, -14, 10], [1, -2, 1]⟩]

theorem numeric5 : certificate 5 5 6 29 87 6
    [-5, 10, -10, 5, -1] rows5 = true := by native_decide

theorem functions5 : AllSeries 5 5 rows5 := checked numeric5
#print axioms functions5

def rows6 : List Formula :=
  [⟨1, [1, 1], [1, -1]⟩,
   ⟨2, [17, 128, -128, 134, -23], [1, -3, 3, -1]⟩,
   ⟨3, [2, 4673, 3944, -18867, 34140, -23577, 9166, -1289], [1, -5, 10, -10, 5, -1]⟩,
   ⟨4, [92, 332, -208, 100], [1, -2, 1]⟩,
   ⟨5, [13, 0, 3], [1, -2, 1]⟩,
   ⟨6, [288, 939, -1660, 2134, -868, 191], [1, -4, 6, -4, 1]⟩,
   ⟨7, [34, -2], [1, -1]⟩]

theorem numeric6 : certificate 6 7 10 27 108 4
    [-5, 10, -10, 5, -1] rows6 = true := by native_decide

theorem functions6 : AllSeries 6 7 rows6 := checked numeric6
#print axioms functions6

def rows7 : List Formula :=
  [⟨1, [8, -6], [1, -1]⟩,
   ⟨2, [2, -1, 26, 16, -33, -32, -18, -56, -18, -12, -6], [1, -2, -1, 3, 0, -3, 4, -2]⟩,
   ⟨3, [11, 12, 36, 352, 680, -154, -1787, -2288, -1694, -1222, 1492, 3670, 4714, 4452, 4236, 2296, 1724, 512, 340, 24, 18], [1, -2, -4, 8, 7, -16, 1, 16, -16, -6, 19, -8, -4, 8, -4]⟩]

theorem numeric7 : certificate 7 3 5 36 144 12
    [-1, -8, 5, 28, -13, -47, 32, 31, -71, 14, 85, -50, -31, 61, -26, -34, 28, -4, -8, 8] rows7 = true := by native_decide

theorem functions7 : AllSeries 7 3 rows7 := checked numeric7
#print axioms functions7

theorem fifteen : AllSeries 5 5 rows5 ∧ AllSeries 6 7 rows6 ∧ AllSeries 7 3 rows7 :=
  ⟨functions5, functions6, functions7⟩

#print axioms fifteen

end Grid.Exact

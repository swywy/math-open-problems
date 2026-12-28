import Blocks
import Steps5
import Steps6
import Steps7

/-!
The main proof does not import Certificates, Transfer, Score or ViaPeriodic.
All finite checks in its dependency graph are verified by the Lean kernel.
-/

namespace Grid

theorem width5 (k : Nat) (h : 1 ≤ k) :
    Dominion 5 (5*k+1) (6*k+2) (if k = 1 then 13 else 8) := by
  cases k with
  | zero => omega
  | succ j =>
    exact Energy.sharp (Energy.M5.limit (j+1) h) _ (unique5 j) (size5 j)
      (by split <;> decide) (works5 j)

theorem width6 (k : Nat) (h : 1 ≤ k) :
    Dominion 6 (7*k+1) (10*k+2) 2 := by
  cases k with
  | zero => omega
  | succ j =>
    exact Energy.sharp (Energy.M6.limit (j+1) h) _ (unique2 rule6 j (by decide))
      rfl (by decide) (works2 rule6 j)

theorem width7 (k : Nat) (h : 1 ≤ k) :
    Dominion 7 (3*k+1) (5*k+2) 2 := by
  cases k with
  | zero => omega
  | succ j =>
    exact Energy.sharp (Energy.M7.limit (j+1) h) _ (unique2 rule7 j (by decide))
      rfl (by decide) (works2 rule7 j)

/-- Su et al., Mathematics 12 (2024), 3408, Conjecture 1(a)-(c),
including the minimum weights. No prior formula for those weights is assumed. -/
theorem conjecture1 (k : Nat) (h : 1 ≤ k) :
    Dominion 5 (5*k+1) (6*k+2) (if k = 1 then 13 else 8) ∧
    Dominion 6 (7*k+1) (10*k+2) 2 ∧
    Dominion 7 (3*k+1) (5*k+2) 2 :=
  ⟨width5 k h, width6 k h, width7 k h⟩

#print axioms conjecture1

theorem classification5 (j : Nat) :
    ∀ w, w ∈ words5 j ↔ w.length = 5*(j+1)+1 ∧ dominates w ∧ weight w = 6*(j+1)+2 := by
  exact exhaustive (width5 (j+1) (by omega)) _ (unique5 j) (size5 j) (works5 j)

theorem classification6 (j : Nat) :
    ∀ w, w ∈ words2 rule6 j ↔
      w.length = 7*(j+1)+1 ∧ dominates w ∧ weight w = 10*(j+1)+2 :=
  exact2 rule6 j (by decide) (width6 (j+1) (by omega))

theorem classification7 (j : Nat) :
    ∀ w, w ∈ words2 rule7 j ↔
      w.length = 3*(j+1)+1 ∧ dominates w ∧ weight w = 5*(j+1)+2 :=
  exact2 rule7 j (by decide) (width7 (j+1) (by omega))

#print axioms classification5
#print axioms classification6
#print axioms classification7

end Grid

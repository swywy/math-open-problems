import Certificates

namespace Grid.Periodic

theorem tail_count (m p q K z : Nat)
    (cycle : T m (p*K+1+p) = translate q (T m (p*K+1)))
    (base : answer m (p*K+1) = some (q*K+2,z))
    (k : Nat) (hk : K ≤ k) :
    answer m (p*k+1) = some (q*k+2,z) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => exact base
  | succ j ih =>
    have bound : p*K+1 ≤ p*(K+j)+1 := by rw [Nat.mul_add]; omega
    have e : p*(K+j.succ)+1 = p*(K+j)+1+p := by
      rw [Nat.add_succ K j, Nat.mul_succ]; omega
    rw [e,periodic_answer cycle _ bound,ih,pay]
    rw [Nat.add_succ K j, Nat.mul_succ]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem width5 (k : Nat) (h : 1 ≤ k) :
    Dominion 5 (5*k+1) (6*k+2) (if k = 1 then 13 else 8) := by
  obtain ⟨c,h1,h2,h3,h4⟩ := finite5
  apply exact_count
  · by_cases b : 4 ≤ k
    · rw [if_neg (show k ≠ 1 by omega)]
      exact tail_count 5 5 6 4 8 c h4 k b
    · have hs : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hs with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  · split <;> decide
  · split <;> decide

theorem width6 (k : Nat) (h : 1 ≤ k) :
    Dominion 6 (7*k+1) (10*k+2) 2 := by
  obtain ⟨c,h1,h2,h3⟩ := finite6
  apply exact_count _ (by decide) (by decide)
  by_cases b : 3 ≤ k
  · exact tail_count 6 7 10 3 2 c h3 k b
  · have hs : k = 1 ∨ k = 2 := by omega
    rcases hs with rfl | rfl
    · exact h1
    · exact h2

theorem width7 (k : Nat) (h : 1 ≤ k) :
    Dominion 7 (3*k+1) (5*k+2) 2 := by
  obtain ⟨c,h1,h2,h3,h4,h5,h6,h7,h8⟩ := finite7
  apply exact_count _ (by decide) (by decide)
  by_cases b : 8 ≤ k
  · exact tail_count 7 3 5 8 2 c h8 k b
  · have hs : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7

/-- Su et al., Mathematics 12 (2024), 3408, Conjecture 1(a)-(c),
including the minimum weights. No prior formula for those weights is assumed. -/
theorem conjecture1 (k : Nat) (h : 1 ≤ k) :
    Dominion 5 (5*k+1) (6*k+2) (if k = 1 then 13 else 8) ∧
    Dominion 6 (7*k+1) (10*k+2) 2 ∧
    Dominion 7 (3*k+1) (5*k+2) 2 :=
  ⟨width5 k h, width6 k h, width7 k h⟩

#print axioms exact_count
#print axioms periodic_answer
#print axioms tail_count
#print axioms finite5
#print axioms finite6
#print axioms finite7
#print axioms conjecture1

end Grid.Periodic

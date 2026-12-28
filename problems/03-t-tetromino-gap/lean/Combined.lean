import Small
import Eleven
import Consequences

/-! End statements. Exact is the minimum deficit under the geometric packing
    definition. The bound-only statement gives an actual packing. -/
namespace Strip

theorem allFour :
    (∀ n : Nat, Exact 5 n (n/5 + wide5.err n)) ∧
    (∀ n : Nat, Exact 7 n (n/7 + wide7.err n)) ∧
    (∀ n : Nat, Exact 9 n (n/17 + wide9.err n)) ∧
    (∀ n : Nat, Exact 11 n (n/35 + wide11.err n)) :=
  ⟨exact5,exact7,exact9,exact11⟩

theorem allCompact :
    (∀ n : Nat, Exact 5 n (n/5 + compact wide5 short5 n)) ∧
    (∀ n : Nat, Exact 7 n (n/7 + compact wide7 short7 n)) ∧
    (∀ n : Nat, Exact 9 n (n/17 + compact wide9 short9 n)) ∧
    (∀ n : Nat, Exact 11 n (n/35 + compact wide11 short11 n)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n;rw [← formula5];exact exact5 n
  · intro n;rw [← formula7];exact exact7 n
  · intro n;rw [← formula9];exact exact9 n
  · intro n;rw [← formula11];exact exact11 n

theorem periods : Least wide5 ∧ Least wide7 ∧ Least wide9 ∧ Least wide11 :=
  ⟨least5,least7,least9,least11⟩

theorem bounds : Sharp wide5 16 4 19 ∧ Sharp wide7 11 4 11 ∧
    Sharp wide9 2 6 14 ∧ Sharp wide11 2 7 29 :=
  ⟨best5,best7,best9,best11⟩

theorem upper {s : Rule} {n lo b f : Nat} (m : Exact s.h n (s.gap n))
    (e : Sharp s lo b f) (hn : lo≤n) :
    ∃ P, Packing s.h n P ∧ s.h*n ≤ 4*P.length + n/s.p + b := by
  obtain ⟨P,H,k⟩ := m.1
  have h := e.1 n hn
  unfold Rule.gap at k
  exact ⟨P,H,by omega⟩

theorem hochberg :
    (∀ n : Nat, 15<n → ∃ P, Packing 5 n P ∧ 5*n ≤ 4*P.length+n/5+4) ∧
    (∀ n : Nat, 10<n → ∃ P, Packing 7 n P ∧ 7*n ≤ 4*P.length+n/7+4) ∧
    (∀ n : Nat, 2≤n → ∃ P, Packing 9 n P ∧ 9*n ≤ 4*P.length+n/17+6) ∧
    (∀ n : Nat, 1<n → ∃ P, Packing 11 n P ∧ 11*n ≤ 4*P.length+n/35+7) :=
  ⟨fun n h => upper (exact5 n) best5 h,
   fun n h => upper (exact7 n) best7 h,
   fun n h => upper (exact9 n) best9 h,
   fun n h => upper (exact11 n) best11 h⟩

#print axioms allFour
#print axioms allCompact
#print axioms periods
#print axioms bounds
#print axioms hochberg
end Strip

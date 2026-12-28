import Chung.Base
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! The second moment for the family of linear forms x + r y. -/
namespace Growth
open Finset
open scoped Pointwise

private def energy {ι κ : Type} [DecidableEq κ] (S : Finset ι) (f : ι → κ) : ℕ :=
  ∑ x ∈ S, #(S.filter fun y => f y = f x)

private theorem collisions {ι κ : Type} [DecidableEq κ] (S : Finset ι) (f : ι → κ) :
    S.card^2 ≤ (S.image f).card * energy S f := by
  have hf : ∀ i ∈ S, f i ∈ S.image f := fun _ hi => mem_image_of_mem _ hi
  let N := fun a => #(S.filter fun x => f x = a)
  have ht : ∑ a ∈ S.image f, N a = S.card := by
    unfold N
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hf]
  have he : energy S f = ∑ a ∈ S.image f, N a ^ 2 := by
    unfold energy
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro a _
    rw [sq]
    exact sum_const_nat (fun i hi => by rw [(mem_filter.mp hi).2])
  rw [he, ← ht]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (S.image f) 1 N

variable {p : ℕ} [Fact p.Prime]

def lin (r : ZMod p) (a : ZMod p × ZMod p) : ZMod p := a.1 + r*a.2

private theorem per_pair (x y : ZMod p × ZMod p) :
    #(univ.filter fun r : ZMod p => lin r y = lin r x) ≤ 1 + if y = x then p else 0 := by
  by_cases h : y = x
  · subst y
    simp [ZMod.card]
  rw [if_neg h, add_zero]
  apply card_le_one.mpr
  intro r hr s hs
  have h1 := (mem_filter.mp hr).2
  have h2 := (mem_filter.mp hs).2
  unfold lin at h1 h2
  have hy : y.2 - x.2 ≠ 0 := by
    intro he
    have h' := sub_eq_zero.mp he
    rw [h'] at h1
    exact h (Prod.ext (add_right_cancel h1) h')
  apply mul_right_cancel₀ hy
  linear_combination h1 - h2

private theorem total_energy (S : Finset (ZMod p × ZMod p)) :
    ∑ r : ZMod p, energy S (lin r) ≤ S.card * (S.card + p) := by
  unfold energy
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ S, (S.card + p) := by
      apply sum_le_sum
      intro x hx
      simp_rw [card_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ y ∈ S, (1 + if y = x then p else 0) := by
          apply sum_le_sum
          intro y _
          rw [← card_filter]
          exact per_pair x y
        _ = _ := by rw [sum_add_distrib, sum_ite_eq', if_pos hx]; simp
    _ = _ := by simp

/-- Right multiplication by each element of H preserves membership in A. -/
def Stable (H A : Finset (ZMod p)) : Prop :=
  ∀ x ∈ A, ∀ h ∈ H, x*h ∈ A


private theorem average_arith {n i e p : ℕ} (hp : 0 < p) (hn : 0 < n)
    (h : n^2 ≤ i*e) (he : p*e ≤ n*(n+p)) :
    min p n ≤ 2*i := by
  let t := min p n
  have ht : t*(n+p) ≤ 2*p*n := by
    have h1 := Nat.mul_le_mul_right n (min_le_left p n)
    have h2 := Nat.mul_le_mul_right p (min_le_right p n)
    unfold t
    nlinarith only [h1, h2]
  apply le_of_mul_le_mul_right _ (show 0 < n^2*p by positivity)
  calc
    _ ≤ t * (i*e*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = i*t*(p*e) := by ring
    _ ≤ i*t*(n*(n+p)) := Nat.mul_le_mul_left _ he
    _ = i*n*(t*(n+p)) := by ring
    _ ≤ i*n*(2*p*n) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

/-- Some linear projection retains at least half the smaller cardinality. -/
theorem good_direction (S : Finset (ZMod p × ZMod p)) (hs : 0 < S.card) :
    ∃ r, min p S.card ≤ 2*(S.image (lin r)).card := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨r,_,hr⟩ := exists_min_image (univ : Finset (ZMod p))
    (fun r => energy S (lin r)) univ_nonempty
  refine ⟨r,average_arith hp hs (collisions _ _) ?_⟩
  have hsum : (∑ _ : ZMod p, energy S (lin r)) ≤ ∑ u : ZMod p, energy S (lin u) :=
    sum_le_sum hr
  simpa [ZMod.card] using hsum.trans (total_energy S)

/-- Additional collisions in all directions in H would exceed the global
second-moment budget. -/
theorem more_than_half {H A B : Finset (ZMod p)} (hB : Stable H B)
    (hbig : p^2 < A.card * B.card * H.card) :
    p < 2*(A+B).card := by
  let S := A ×ˢ B
  let n := S.card
  have heqn : n = A.card * B.card := card_product ..
  have hlarge : p^2 < n * H.card := by rwa [heqn]
  have hn : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega, zero_mul] at hlarge
    omega
  by_contra! hsmall
  have hdir (r : ZMod p) :
      n^2 + (if r ∈ H then n^2 else 0) ≤ p * energy S (lin r) := by
    have h := collisions S (lin r)
    change n^2 ≤ _ at h
    by_cases hr : r ∈ H
    · rw [if_pos hr, ← two_mul]
      have hi : S.image (lin r) ⊆ A+B := by
        intro x hx
        obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        change a + r*b ∈ A+B
        rw [mul_comm]
        exact add_mem_add ha (hB b hb r hr)
      calc
        _ ≤ 2*((S.image (lin r)).card * energy S (lin r)) := Nat.mul_le_mul_left _ h
        _ ≤ p * energy S (lin r) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (card_le_card hi)).trans hsmall)
    · rw [if_neg hr, add_zero]
      have hi := (S.image (lin r)).card_le_univ
      rw [ZMod.card] at hi
      exact h.trans (Nat.mul_le_mul_right _ hi)
  have hs : (∑ r : ZMod p, (n^2 + if r ∈ H then n^2 else 0)) ≤
      p * (n * (n+p)) := by
    apply le_trans (sum_le_sum fun r _ => hdir r)
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (total_energy S)
  rw [sum_add_distrib, sum_ite_mem] at hs
  simp only [sum_const, card_univ, ZMod.card, univ_inter, smul_eq_mul] at hs
  have hh := Nat.mul_lt_mul_of_pos_left hlarge hn
  nlinarith only [hh,hs]
end Growth

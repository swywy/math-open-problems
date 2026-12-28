import Growth.Primes
import Growth.Cosets
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-! A usable mixed-coset lemma for powers of a prescribed integer. -/
namespace Growth
open Finset

theorem period {q m : ℕ} (hm : 0 < m) (hq : Nat.Coprime q m) :
    ∃ D : ℕ, 0 < D ∧ q^D ≡ 1 [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime q hq
  refine ⟨orderOf u,orderOf_pos u,(ZMod.natCast_eq_natCast_iff _ _ m).mp ?_⟩
  rw [Nat.cast_pow, Nat.cast_one, ← ZMod.coe_unitOfCoprime q hq,
    ← Units.val_pow_eq_pow_val]
  change (↑(u^orderOf u) : ZMod m) = 1
  rw [pow_orderOf_eq_one,Units.val_one]

theorem choose_count {m a : ℕ} (hm : 0 < m) (ha : Nat.Coprime a m) (c K : ℕ) :
    ∃ s : ℕ, K < s ∧ m ∣ c+s*a := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b,hb⟩ := ((ZMod.isUnit_iff_coprime _ _).mpr ha).exists_left_inv
  let y : ZMod m := -(c:ZMod m)*b
  refine ⟨y.val+(K+1)*m,?_,(ZMod.natCast_eq_zero_iff _ m).mp ?_⟩
  · have := Nat.le_mul_of_pos_right (K+1) hm
    omega
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero]
    unfold y
    rw [mul_assoc,hb,mul_one,add_neg_cancel]

theorem power_prime {q D : ℕ} (hq : 1 < q) (hD : 0 < D) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ q ∧ ∃ H : Finset (ZMod p),
      (∀ x ∈ H, ∃ t : ℕ, x = ((q:ZMod p)^D)^t) ∧
      (∀ xs : List (ZMod p), (∀ x ∈ xs, x ≠ 0) → 4096 ≤ xs.length →
        ∀ x : ZMod p, x ∈ sums H xs) := by
  classical
  let g := q^D
  have hg : 1 < g := Nat.one_lt_pow hD.ne' hq
  obtain ⟨p,t,hp,hpg,hkt,hsize,havoid⟩ := prime_for_powers hg (2^30)
  letI : Fact p.Prime := ⟨hp⟩
  have hgnz : (g : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hpg
  let H := univ.filter (fun x : ZMod p => ∃ i : ℕ, x = (g:ZMod p)^i)
  have hi (i : ℕ) : (g:ZMod p)^i ∈ H := mem_filter.mpr ⟨mem_univ _,i,rfl⟩
  have hsep (i j : ℕ) (hij : i < j) (hj : j < t) :
      (g:ZMod p)^i ≠ (g:ZMod p)^j := by
    intro he
    have h1 : (g:ZMod p)^(j-i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i hgnz)
      rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
    apply havoid (j-i) (by omega) (by omega)
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < g)), Nat.cast_pow, h1,
      Nat.cast_one, sub_self]
  have hcard : t ≤ H.card := by
    rw [← card_range t]
    apply card_le_card_of_injOn (fun i => (g:ZMod p)^i) (fun i _ => hi i)
    intro i hi' j hj' he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact False.elim (hsep i j hh (mem_range.mp hj') he)
    · exact hh
    · exact False.elim (hsep j i hh (mem_range.mp hi') he.symm)
  have hfield := H.card_le_univ
  rw [ZMod.card] at hfield
  have hst : Stable H H := by
    intro x hx y hy
    obtain ⟨i,rfl⟩ := (mem_filter.mp hx).2
    obtain ⟨j,rfl⟩ := (mem_filter.mp hy).2
    rw [←pow_add]; exact hi _
  refine ⟨p,hp,fun h => hpg (dvd_trans h (dvd_pow_self _ hD.ne')),H,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (mem_filter.mp hx).2
    exact ⟨i,by unfold g; rw [Nat.cast_pow]⟩
  · intro xs hn hs
    exact mixed_cosets (by omega) hst ⟨_,hi 0⟩
      (hsize.le.trans (Nat.pow_le_pow_left hcard _)) hn hs
end Growth

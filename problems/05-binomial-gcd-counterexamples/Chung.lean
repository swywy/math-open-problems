import Chung.Kernel
import Chung.Band

/-! Negative answer to the final question on p. 11 of Chung, arXiv:2612.11603v1. -/
namespace Chung

def family (t : ℕ) : ℕ := row (expo.map (· + step*t))

theorem family_strict : StrictMono family := by
  intro a b h
  exact row_lt_mono_shift expo _ _ (Nat.mul_lt_mul_of_pos_left h step_pos) expo_ne_nil

theorem interior (t k : ℕ) (hk : 1 < k) (hlt : k+1 < family t)
    (hcop : Nat.Coprime (family t) k) : 32 ∣ (family t).choose k :=
  all_interior gap_ok valid_ok cover_ok t k hk hlt hcop

theorem family_counterexample (t : ℕ) : Counterexample (family t) :=
  band_transfer (good_shift gap_ok (step*t)) (by simpa using expo_ne_nil) (interior t)

private theorem excludes_two {l : List ℕ} (hl : 2 ≤ l.length) (hg : Good l) (r : ℕ) :
    row l ≠ 2^r + 2 := by
  cases l with
  | nil => simp at hl
  | cons x xs =>
    obtain ⟨_,_,hupper⟩ := top_bounds hg
    have htail : 2 < row xs := by
      cases xs with
      | nil => simp at hl
      | cons y ys =>
        rw [Good] at hg
        exact (top_bounds hg.2.2).1
    intro heq
    have hx : 8 * 2^x = 2^(3+x) := by rw [pow_add]; rfl
    rcases le_or_gt r (3+x) with h|h
    · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) h
      rw [row_cons] at heq
      omega
    · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show 3+x+1 ≤ r from h)
      rw [pow_succ] at hpow
      omega

theorem family_not_special (t r : ℕ) : family t ≠ 2^r + 2 :=
  excludes_two (by rw [List.length_map]; decide +kernel) (good_shift gap_ok (step*t)) r

theorem infinitely_many :
    {n : ℕ | Counterexample n ∧ ∀ r : ℕ, n ≠ 2^r + 2}.Infinite :=
  Set.infinite_of_injective_forall_mem family_strict.injective
    (fun t => ⟨family_counterexample t, family_not_special t⟩)

/-- The bound fails even with an explicit nonempty central band, q ∣ n,
exclusion of the exceptional shape 2^r+2 and an arbitrary lower cutoff. -/
theorem refute_bound (cutoff : ℕ) :
    ¬ ∀ n P p e q : ℕ, cutoff ≤ n → 2 < n → Even n → ¬ IsPrimePow n →
        (∀ r : ℕ, n ≠ 2^r + 2) → MaxPower n P p e →
        (indices n P).Nonempty → G n P ≠ n*p → q.Prime → q ∣ n → δ n P p q ≤ 2 := by
  intro h
  obtain ⟨hn, he, hnp, hd, ⟨P,p,e,hm⟩, hall⟩ := family_counterexample cutoff
  obtain ⟨hw, _, _, _, hne, hδ⟩ := hall P p e hm
  have hh := h _ P p e 2 (family_strict.id_le cutoff) hn he hnp
    (family_not_special cutoff) hm ⟨_,hw⟩ hne Nat.prime_two hd
  omega

end Chung

#print axioms Chung.interior
#print axioms Chung.family_counterexample
#print axioms Chung.family_not_special
#print axioms Chung.infinitely_many
#print axioms Chung.refute_bound

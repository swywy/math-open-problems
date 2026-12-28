import Chung.Forms

/-! Kummer's theorem and the four possible cut levels for each block.
We count crossings above the mandatory units carry separately. -/
namespace Chung
open Finset

def Budget (n k b : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ b ∧ ∀ j : ℕ, 2 ≤ j → n % 2^j < k % 2^j → j ∈ S

theorem kummer_budget {n k : ℕ} (hk : k ≤ n) (hn : n % 4 = 2) (hko : k % 2 = 1)
    (hv : (n.choose k).factorization 2 ≤ 4) : Budget n k 3 := by
  let top := Nat.log 2 n + 2
  let S := (Ico 1 top).filter fun i => 2^i ≤ k % 2^i + (n-k) % 2^i
  have count : S.card ≤ 4 := by
    rw [Nat.factorization_choose Nat.prime_two hk (show Nat.log 2 n < top by unfold top; omega)] at hv
    exact hv
  have hu : 1 ∈ S := by
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨le_rfl, by unfold top; omega⟩, by simp only [pow_one]; omega⟩
  refine ⟨S.erase 1, by rw [card_erase_of_mem hu]; omega, ?_⟩
  intro j hj hcross
  have hJ : j < top := by
    by_contra! h
    have hpow : n < 2^j := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      (Nat.pow_le_pow_right (by decide) (by unfold top at h; omega))
    rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (lt_of_le_of_lt hk hpow)] at hcross
    omega
  refine mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hJ⟩, ?_⟩⟩
  by_contra! h
  have heq : n % 2^j = k % 2^j + (n-k) % 2^j := by
    calc
      _ = (k + (n-k)) % 2^j := by rw [Nat.add_sub_of_le hk]
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  omega

private theorem wt_bound {s a : ℕ} (hs : s ≤ 3) (ha : a * 2^s ≤ 8) :
    wt (a * 2^s) + s ≤ 3 := by
  have ha' : a ≤ 8 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) ha
  interval_cases s <;> interval_cases a <;> first | decide | (norm_num at ha)

/-- Unless a cut is available at 2^(e+s), the crossing at e+s consumes
one unit. After at most three such payments the cut must be available. -/
theorem split_block {e r k b : ℕ} (he : 4 ≤ e) (hr : r < 2^e) (hk : k ≤ r + 8*2^e)
    (hodd : k % 2 = 1) (hb : b ≤ 3) (hc : Budget (r + 8*2^e) k b) :
    ∃ c l : ℕ, c ≤ 8 ∧ wt c ≤ b ∧ l ≤ r ∧ l % 2 = 1 ∧
      k = l + c * 2^e ∧ Budget r l (b - wt c) := by
  obtain ⟨S, hsize, cover⟩ := hc
  suffices H : ∀ (s : ℕ), s ≤ 3 → ∀ T : Finset ℕ, T.card + 3 ≤ b+s →
      (∀ j : ℕ, 2 ≤ j → j ≤ e+s → (r + 8*2^e) % 2^j < k % 2^j → j ∈ T) →
      ∃ c l : ℕ, c ≤ 8 ∧ wt c ≤ b ∧ l ≤ r ∧ l % 2 = 1 ∧
        k = l + c * 2^e ∧ Budget r l (b - wt c) from
    H 3 le_rfl S (by omega) (fun j hj _ => cover j hj)
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs T ht hp
    have modr (j : ℕ) (hj : j ≤ e+s) : (r+8*2^e) % 2^j = r % 2^j := by
      have hd : 2^j ∣ 8*2^e := by
        rw [mul_comm, show 8 = (2:ℕ)^3 by decide, ← pow_add]
        exact Nat.pow_dvd_pow _ (by omega)
      exact (Nat.ModEq.refl r).add hd.modEq_zero_nat |>.trans (by rw [add_zero])
    have hr' : r < 2^(e+s) :=
      lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hcut : k % 2^(e+s) ≤ r
    · let l := k % 2^(e+s)
      let a := k / 2^(e+s)
      have hde : k = l + a * 2^s * 2^e := by
        have h := (Nat.mod_add_div k (2^(e+s))).symm
        change k = l + 2^(e+s) * a at h
        rw [pow_add] at h
        rw [h]; ring
      have ha : a * 2^s ≤ 8 := by
        by_contra! h
        have h' := Nat.mul_le_mul_right (2^e) (show 9 ≤ a * 2^s by omega)
        omega
      have hw := wt_bound hs ha
      have hodd' : l % 2 = 1 := by
        have hd : 2 ∣ 2^(e+s) := dvd_pow_self 2 (by omega)
        exact (Nat.mod_mod_of_dvd k hd).trans hodd
      refine ⟨a * 2^s, l, ha, by omega, hcut, hodd', hde, T, by omega, ?_⟩
      intro j hj hbad
      have jle : j ≤ e+s := by
        by_contra! jgt
        have hq := lt_of_lt_of_le hr' (Nat.pow_le_pow_right (by decide) jgt.le)
        rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (lt_of_le_of_lt (show l ≤ r from hcut) hq)] at hbad
        exact (not_lt_of_ge hcut) hbad
      apply hp j hj jle
      rw [modr j jle]
      unfold l at hbad
      rw [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 jle)] at hbad
      exact hbad
    · have hm : e+s ∈ T := by
        apply hp _ (by omega) le_rfl
        rw [modr _ le_rfl, Nat.mod_eq_of_lt hr']
        omega
      have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨_, hm⟩)
      have hs0 : 0 < s := by omega
      apply ih (s-1) (by omega) (by omega) (T.erase (e+s))
      · rw [card_erase_of_mem hm]
        omega
      · intro j hj hlt hbad
        exact mem_erase.mpr ⟨by omega, hp j hj (by omega) hbad⟩

theorem low_form {es : List ℕ} (hg : Good es) {k b : ℕ} (hk : k ≤ row es)
    (hodd : k % 2 = 1) (hb : b ≤ 3) (hc : Budget (row es) k b) :
    ∃ cs ∈ forms es.length b, k = lower cs es := by
  induction es generalizing k b with
  | nil =>
    change k ≤ 2 at hk
    exact ⟨[], by simp [forms], show k = 1 by omega⟩
  | cons e es ih =>
    rw [Good] at hg
    rw [row_cons] at hk hc
    obtain ⟨c, l, hc8, hw, hl, hlodd, heq, hnew⟩ :=
      split_block hg.1 hg.2.1 hk hodd hb hc
    obtain ⟨cs, hcs, hval⟩ := ih hg.2.2 hl hlodd (by omega) hnew
    refine ⟨c :: cs, forms_cons hc8 hw hcs, ?_⟩
    rw [lower_cons, ← hval, heq]

end Chung

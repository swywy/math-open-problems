import Growth.Blocks

/-! A low valuation forces at most T nontrivial coefficients.
A cut at level j is crossed when n mod q^j is below k mod q^j. -/
namespace Growth
open Finset

def Budget (q n k b : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ b ∧ ∀ j : ℕ, 2 ≤ j → n % q^j < k % q^j → j ∈ S

variable {q n k b T e r : ℕ}

theorem carry_budget (hq : q.Prime) (hn : q ∣ n) (hk : k ≤ n) (hkq : k%q ≠ 0)
    (hv : (n.choose k).factorization q ≤ T+1) : Budget q n k T := by
  let top := Nat.log q n + 2
  let S := (Ico 1 top).filter fun i => q^i ≤ k % q^i + (n-k) % q^i
  have count : S.card ≤ T+1 := by
    rw [Nat.factorization_choose hq hk (show Nat.log q n < top by unfold top; omega)] at hv
    exact hv
  have cross (j : ℕ) (hj : 1 ≤ j) (hbad : n % q^j < k % q^j) : j ∈ S := by
    have hJ : j < top := by
      by_contra! h
      have hpow : n < q^j := lt_of_lt_of_le (Nat.lt_pow_succ_log_self hq.one_lt n)
        (Nat.pow_le_pow_right hq.pos (by unfold top at h; omega))
      rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt (lt_of_le_of_lt hk hpow)] at hbad
      omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hJ⟩,?_⟩
    by_contra! h
    have heq : n % q^j = k % q^j + (n-k) % q^j := by
      calc
        _ = (k + (n-k)) % q^j := by rw [Nat.add_sub_of_le hk]
        _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt h]
    rw [heq] at hbad
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) hbad
  have hu : 1 ∈ S := cross _ le_rfl (by rw [pow_one,Nat.mod_eq_zero_of_dvd hn]; omega)
  refine ⟨S.erase 1, by rw [card_erase_of_mem hu]; omega, ?_⟩
  intro j hj hbad
  exact mem_erase.mpr ⟨by omega,cross j (by omega) hbad⟩

/-- A crossing at the bottom would cause T+1 crossings in the interval.
A coefficient strictly between 0 and q^T forces a crossing at the top. -/
theorem cut (hq : q.Prime) (he : 2 ≤ e) (hr : r < q^e) (hk : k ≤ r + q^T*q^e)
    (hb : b ≤ T) (hc : Budget q (r + q^T*q^e) k b) :
    ∃ d l, d ≤ q^T ∧ l ≤ r ∧ l % q = k % q ∧ k = l + d*q^e ∧
      fee (q^T) d ≤ b ∧ Budget q r l (b - fee (q^T) d) := by
  obtain ⟨S,hS,cover⟩ := hc
  let l := k%q^e
  let d := k/q^e
  have hdec : k = l + d*q^e := (Nat.mod_add_div' k (q^e)).symm
  have hd : d ≤ q^T := by
    apply (Nat.div_le_iff_le_mul (pow_pos hq.pos e)).mpr
    omega
  have modr (j : ℕ) (hj : j ≤ e+T) : (r+q^T*q^e) % q^j = r % q^j := by
    have hdiv : q^j ∣ q^T*q^e := by
      rw [← pow_add]; exact Nat.pow_dvd_pow q (by omega)
    exact (Nat.ModEq.refl r).add hdiv.modEq_zero_nat |>.trans (by rw [add_zero])
  have hl : l ≤ r := by
    by_contra! h
    have hsub : Icc e (e+T) ⊆ S := by
      intro j hj
      obtain ⟨hje,hjt⟩ := mem_Icc.mp hj
      apply cover _ (by omega)
      have hle : l ≤ k%q^j := by
        have haux := Nat.mod_le (k % q^j) (q^e)
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q hje)] at haux
        exact haux
      rw [modr j hjt,Nat.mod_eq_of_lt (hr.trans_le (Nat.pow_le_pow_right hq.pos hje))]
      omega
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hcost : (S.erase (e+T)).card + fee (q^T) d ≤ b := by
    unfold fee
    split
    · exact (card_le_card (erase_subset _ _)).trans hS
    · next h =>
      have hmem : e+T ∈ S := by
        apply cover _ (by omega)
        have heq : q^(e+T) = q^T*q^e := by rw [add_comm,pow_add]
        have hlt : k < q^(e+T) := by
          have h1 := Nat.mul_le_mul_right (q^e) (show d+1 ≤ q^T by omega)
          rw [add_mul, one_mul] at h1
          omega
        have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => h (Or.inl h0))
        have hh := Nat.le_mul_of_pos_left (q^e) hdpos
        rw [modr _ le_rfl,Nat.mod_eq_of_lt (hr.trans_le (Nat.pow_le_pow_right hq.pos (by omega : e ≤ e+T))),
          Nat.mod_eq_of_lt hlt]
        exact (hr.trans_le hh).trans_le (hdec.symm ▸ Nat.le_add_left _ l)
      have := card_pos.mpr (show S.Nonempty from ⟨_,hmem⟩)
      rw [card_erase_of_mem hmem]
      omega
  refine ⟨d,l,hd,hl,Nat.mod_mod_of_dvd k (dvd_pow_self q (by omega)),hdec,by omega,
    S.erase (e+T),by omega,?_⟩
  intro j hj hbad
  have hj' : j < e := by
    by_contra! h
    have hu := hr.trans_le (Nat.pow_le_pow_right hq.pos h)
    rw [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt (hl.trans_lt hu)] at hbad
    omega
  apply mem_erase.mpr
  refine ⟨by omega,cover j hj ?_⟩
  rw [modr j (by omega)]
  unfold l at hbad
  rwa [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow q hj'.le)] at hbad

theorem low_form {es : List ℕ} (hq : q.Prime) (hg : good q (q^T) es)
    (hk : k ≤ row q (q^T) es) (hkq : k%q ≠ 0) (hb : b ≤ T)
    (hc : Budget q (row q (q^T) es) k b) :
    ∃ ds, ds.length = es.length ∧ valid (q^T) ds ∧ cost (q^T) ds ≤ b ∧
      k = k%q + dot q ds es := by
  induction es generalizing k b with
  | nil =>
    rw [row_nil] at hk
    have hlt : k < q := lt_of_le_of_ne hk (by intro h; rw [h,Nat.mod_self] at hkq; contradiction)
    exact ⟨[],rfl,by simp [valid],Nat.zero_le _,by simp [dot,Nat.mod_eq_of_lt hlt]⟩
  | cons e es ih =>
    rw [good_cons] at hg
    rw [row_cons] at hk hc
    obtain ⟨d,l,hd,hl,hle,hdec,hfee,hnew⟩ :=
      cut hq hg.1 (by omega : row q (q^T) es < q^e) hk hb hc
    obtain ⟨ds,hlen,hv,ht,hval⟩ := ih hg.2.2 hl (by rwa [hle]) (by omega) hnew
    refine ⟨d::ds,by simp [hlen],?_,by rw [cost]; omega,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hd
      · exact hv _ hx
    · rw [dot]; omega

end Growth

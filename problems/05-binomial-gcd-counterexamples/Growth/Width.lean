import Growth.Transfer

/-! Reconcile the first definition of b(n) on p. 2 of Chung with n-P
on the constructed rows, and recover np | gcd B₁ independently of any
asymptotic theorem in that paper. -/
namespace Growth
open Finset
open Chung (MaxPower G mem_indices)

variable {n k p P e q T : ℕ} {es : List ℕ}

/-- No coprimality restriction enters this definition. -/
def CommonDivisor (n b : ℕ) : Prop :=
  ∃ d : ℕ, 1 < d ∧ ∀ k : ℕ, b < k → k < n-b → d ∣ n.choose k

def FirstWidth (n b : ℕ) : Prop :=
  CommonDivisor n b ∧ ∀ a : ℕ, a < b → ¬ CommonDivisor n a

/-- The leading summand exceeds twice the tail. -/
theorem tight (hq : q.Prime) (hT : 0 < T) (hg : good q (q^T) es) (hne : es ≠ [])
    (hm : MaxPower (row q (q^T) es) P p e) : 2*(row q (q^T) es - P) < P := by
  cases es with
  | nil => contradiction
  | cons x xs =>
    rw [good_cons] at hg
    have hpow : IsPrimePow (q^T*q^x) :=
      (isPrimePow_nat_iff _).mpr ⟨q,T+x,hq,by omega,pow_add ..⟩
    have hle : q^T*q^x ≤ row q (q^T) (x::xs) := by rw [row_cons]; omega
    have hP := hm.2.2.2.2 _ hpow hle
    have hQ := hq.two_le.trans (Nat.le_self_pow hT.ne' q)
    have hh := Nat.mul_le_mul_right (q^x) hQ
    rw [row_cons]
    omega

private theorem carries_at_power (hp : p.Prime) (he : 0 < e) (heq : p^e = P)
    (hP : P ≤ n) (hk : k < P) (hl : n-k < P) : p ∣ n.choose k := by
  have hn : k ≤ n := by omega
  apply (hp.dvd_iff_one_le_factorization (Nat.choose_pos hn).ne').mpr
  let top := Nat.log p n + e + 1
  rw [Nat.factorization_choose hp hn (show Nat.log p n < top by unfold top; omega)]
  apply card_pos.mpr
  refine ⟨e,mem_filter.mpr ⟨mem_Ico.mpr ⟨he,by unfold top; omega⟩,?_⟩⟩
  rw [heq,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl]
  omega

private theorem no_carry (hp : p.Prime) (hkn : k ≤ n)
    (hd : p^Nat.log p n ∣ k) : ¬p ∣ n.choose k := by
  intro h
  have hv := (hp.dvd_iff_one_le_factorization (Nat.choose_pos hkn).ne').mp h
  rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _)] at hv
  obtain ⟨i,hi⟩ := card_pos.mp hv
  obtain ⟨hi,hcarry⟩ := mem_filter.mp hi
  have hid : p^i ∣ k := (Nat.pow_dvd_pow p (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).trans hd
  rw [Nat.mod_eq_zero_of_dvd hid,zero_add] at hcarry
  exact (Nat.not_le_of_gt (Nat.mod_lt (n-k) (pow_pos hp.pos i))) hcarry

/-- The minimum in the original definition exists and equals n-P on these rows.
For each possible common prime r, choose the largest multiple ≤ P
of r^(floor(log_r n)). This index works against every smaller cutoff. -/
theorem first_width (hm : MaxPower n P p e) (ht : 2*(n-P) < P) :
    FirstWidth n (n-P) := by
  obtain ⟨hp,he,heq,hP,hmax⟩ := hm
  constructor
  · refine ⟨p,hp.one_lt,?_⟩
    intro k hl hu
    exact carries_at_power hp he heq hP (by omega) (by omega)
  intro a ha h
  obtain ⟨d,hd,hcommon⟩ := h
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd.ne'
  let z := r^Nat.log r n
  have hz : 0 < z := pow_pos hr.pos _
  have hzP : z ≤ P := by
    by_cases hlog : Nat.log r n = 0
    · simp only [z,hlog,pow_zero]; omega
    · exact hmax z ((isPrimePow_nat_iff _).mpr ⟨r,_,hr,Nat.pos_of_ne_zero hlog,rfl⟩)
        (Nat.pow_log_le_self r (show n ≠ 0 by omega))
  let j := P - P%z
  have hjd : z ∣ j := Nat.dvd_sub_mod _
  have hrem := Nat.mod_lt P hz
  have hzj := Nat.le_of_dvd (show 0 < j by unfold j; omega) hjd
  have hjP : j ≤ P := Nat.sub_le _ _
  have hmid : n-P < j := by unfold j at *; omega
  exact no_carry hr (hjP.trans hP) hjd
    (hrd.trans (hcommon j (by omega) (by omega)))

/-- The baseline np divides every coprime entry in the band for P < n.
The factor p also divides the entry one row and one column back. -/
theorem baseline_dvd (hm : MaxPower n P p e) (hPn : P < n) :
    n*p ∣ G n P := by
  obtain ⟨hp,he,heq,hP,_⟩ := hm
  apply Finset.dvd_gcd
  intro a ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  obtain ⟨hl,hu,hc⟩ := mem_indices.mp hk
  have hprev : p ∣ (n-1).choose (k-1) :=
    carries_at_power hp he heq (by omega) (by omega) (by omega)
  have heq' : n * (n-1).choose (k-1) = n.choose k * k := by
    have h := Nat.succ_mul_choose_eq (n-1) (k-1)
    rwa [show (n-1).succ = n by omega,show (k-1).succ = k by omega] at h
  change n*p ∣ n.choose k
  by_cases hd : p ∣ k
  · have hcop := Nat.Coprime.of_dvd_right hd hc
    refine hcop.mul_dvd_of_dvd_of_dvd (hc.dvd_of_dvd_mul_right ?_)
      (carries_at_power hp he heq hP hu (by omega))
    rw [← heq']
    exact Nat.dvd_mul_right ..
  · apply (hc.mul_left (hp.coprime_iff_not_dvd.mpr hd)).dvd_of_dvd_mul_right
    rw [← heq']
    exact Nat.mul_dvd_mul_left n hprev

end Growth

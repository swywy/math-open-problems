import Growth.Sparse
import Growth.Carries
import Chung.Band

/-! Transfer from the construction to the exact quantities in Chung's question. -/
namespace Growth
open Finset
open Chung (MaxPower indices B₁ G δ mem_indices)

variable {q n Q T P p e : ℕ} {es : List ℕ}

/-- The conclusion is proved for all coprime interior indices, excluding only
the two endpoints 1 and n-1. No size bound on a prime gap enters. -/
theorem interior_of_cover (hq : q.Prime) (hT : 0 < T) (hg : good q (q^T) es)
    (hcov : Covered q (q^T) T es) (k : ℕ) (hk : 1 < k) (hlt : k+1 < row q (q^T) es)
    (hc : (row q (q^T) es).Coprime k) :
    T+2 ≤ ((row q (q^T) es).choose k).factorization q := by
  have hd := row_dvd q hT es
  have hmod : k%q ≠ 0 := fun he => hq.ne_one
    (Nat.eq_one_of_dvd_coprimes hc hd (Nat.dvd_of_mod_eq_zero he))
  have hle : k ≤ row q (q^T) es := by omega
  by_contra! hv
  have hb := carry_budget hq hd hle hmod (show _ ≤ T+1 by exact Nat.le_of_lt_succ hv)
  obtain ⟨ds,hl,hv',hcost,heq⟩ := low_form hq hg hle hmod le_rfl hb
  have hc' : (row q (q^T) es).Coprime (k%q + dot q ds es) := heq ▸ hc
  have hh := hcov _ _ (Nat.pos_of_ne_zero hmod) (Nat.mod_lt _ hq.pos) hl hv' hcost hc'
  omega

private theorem total_dvd (hg : good q Q es) : q^2 ∣ total q es := by
  induction es with
  | nil => exact dvd_zero _
  | cons e es ih =>
    rw [good_cons] at hg
    exact Nat.dvd_add (Nat.pow_dvd_pow _ hg.1) (ih hg.2.2)

theorem exact_valuation (hq : q.Prime) (hg : good q (q^T) es) :
    ¬ q^2 ∣ row q (q^T) es := by
  intro h
  have h2 : q^2 ∣ q^T * total q es := dvd_mul_of_dvd_right (total_dvd hg) _
  have hd := (Nat.dvd_add_iff_left h2).mpr h
  have hle := Nat.le_of_dvd hq.pos hd
  have hgt := Nat.pow_lt_pow_right hq.one_lt (show 1 < 2 by decide)
  rw [pow_one] at hgt
  omega

theorem not_prime_power (h2 : 2 ∣ n) (h7 : 7 ∣ n) : ¬IsPrimePow n := by
  intro hn
  obtain ⟨a,b,ha,_,heq⟩ := (isPrimePow_nat_iff _).mp hn
  rw [←heq] at h2 h7
  have hx := (ha.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow h2)
  have hy := (ha.dvd_iff_eq (by decide : 7 ≠ 1)).mp (Nat.prime_seven.dvd_of_dvd_pow h7)
  omega

theorem not_special (h7 : 7 ∣ n) (r : ℕ) : n ≠ 2^r+2 := by
  have aux (j : ℕ) : 2^j%7 = 1 ∨ 2^j%7 = 2 ∨ 2^j%7 = 4 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h|h <;> rw [h] <;> decide
  intro he
  have h := aux r
  rw [he] at h7
  omega

theorem max_lower (hq : q.Prime) (hg : good q (q^T) es) (hne : es ≠ [])
    (hm : MaxPower (row q (q^T) es) P p e) : row q (q^T) es + 4 < 2*P := by
  cases es with
  | nil => contradiction
  | cons x xs =>
    rw [good_cons] at hg
    have hq' := hq.pos
    have hpow : IsPrimePow (q^T*q^x) :=
      (isPrimePow_nat_iff _).mpr ⟨q,T+x,hq,by omega,pow_add ..⟩
    have hle : q^T*q^x ≤ row q (q^T) (x::xs) := by rw [row_cons]; omega
    have hP := hm.2.2.2.2 _ hpow hle
    have hh := Nat.le_mul_of_pos_left (q^x) (pow_pos hq' T)
    rw [row_cons]
    omega

theorem central_nonempty (h2 : 2 ∣ n) (hPn : P ≤ n) (hP : n+4 < 2*P) :
    (indices n P).Nonempty := by
  by_cases h : n%4 = 2
  · exact ⟨_,Chung.band_witness h hPn hP⟩
  let k := n/2-1
  have hodd : ¬ 2 ∣ k := by unfold k; omega
  have hd : Nat.gcd n k ∣ 2 := by
    have hh := Nat.dvd_sub (Nat.gcd_dvd_left n k) ((Nat.gcd_dvd_right n k).mul_left 2)
    rwa [show n-2*k=2 by unfold k; omega] at hh
  have hcop : n.Coprime k := Nat.eq_one_of_dvd_coprimes
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd) hd (Nat.gcd_dvd_right n k)
  exact ⟨k,mem_indices.mpr ⟨by unfold k; omega,by unfold k; omega,hcop⟩⟩

theorem product_bound (hq : q.Prime) (hn : 0 < n)
    (h2 : ¬q^2 ∣ n) (hp : p.Prime) : (n*p).factorization q ≤ 2 := by
  have hlt : n.factorization q < 2 :=
    lt_of_not_ge (mt (hq.pow_dvd_iff_le_factorization hn.ne').mpr h2)
  have hle : p.factorization q ≤ 1 := by
    rw [hp.factorization]
    by_cases he : p = q
    · simp [he]
    · simp [Ne.symm he]
  rw [Nat.factorization_mul hn.ne' hp.ne_zero,Finsupp.add_apply]
  omega

/-- The untruncated difference of valuations is also recorded over ℤ. -/
def excess (n P p q : ℕ) : ℤ :=
  ((G n P).factorization q : ℤ) - ((n*p).factorization q : ℤ)

theorem transfer (hq : q.Prime) (hT : 0 < T) (hn : 2 < n) (h2 : 2 ∣ n)
    (hnp : ¬IsPrimePow n) (hval : ¬ q^2 ∣ n) (hm : MaxPower n P p e) (hP : n+4 < 2*P)
    (hi : ∀ k : ℕ, 1 < k → k+1 < n → n.Coprime k → T+2 ≤ (n.choose k).factorization q) :
    (indices n P).Nonempty ∧ 0 < G n P ∧ q^(T+2) ∣ G n P ∧
      (n*p).factorization q + T ≤ (G n P).factorization q ∧ G n P ≠ n*p ∧
      T ≤ δ n P p q ∧ (T : ℤ) ≤ excess n P p q := by
  obtain ⟨hp,he,heq,hPn,_⟩ := hm
  have hlt : P < n := by
    refine lt_of_le_of_ne hPn fun h => hnp ?_
    exact (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,heq.trans h⟩
  have hne := central_nonempty h2 hPn hP
  have hpos : 0 < G n P := by
    obtain ⟨k,hk⟩ := hne
    have hmem := mem_image_of_mem (Nat.choose n) hk
    have hkP := (mem_indices.mp hk).2.1
    exact Nat.pos_of_dvd_of_pos (gcd_dvd (f := id) hmem) (Nat.choose_pos (by omega : k ≤ n))
  have hd : q^(T+2) ∣ G n P := by
    apply Finset.dvd_gcd
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2',h3⟩ := mem_indices.mp hk
    exact (hq.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega : k ≤ n)).ne').mpr
      (hi k (by omega) (by omega) h3)
  have hv := (hq.pow_dvd_iff_le_factorization hpos.ne').mp hd
  have hb := product_bound hq (by omega : 0 < n) hval hp
  refine ⟨hne,hpos,hd,by omega,?_,by unfold δ; omega,by unfold excess; omega⟩
  intro heq'
  rw [heq'] at hv
  omega

end Growth

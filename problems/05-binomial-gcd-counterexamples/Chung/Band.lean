import Chung.Forms
import Mathlib.Algebra.IsPrimePow

/-! Definitions following Chung, arXiv:2612.11603v1, pp. 2, 3, 8 and 11.
P is the largest prime power at most n, with prime base p and exponent e. -/
namespace Chung
open Finset

def MaxPower (n P p e : ℕ) : Prop :=
  p.Prime ∧ 0 < e ∧ p^e = P ∧ P ≤ n ∧ ∀ Q : ℕ, IsPrimePow Q → Q ≤ n → Q ≤ P

theorem exists_maxPower (n : ℕ) (hn : 2 ≤ n) : ∃ P p e, MaxPower n P p e := by
  let S := (range (n+1)).filter IsPrimePow
  have ht : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),
    (isPrimePow_nat_iff _).mpr ⟨2,1,Nat.prime_two,one_pos,rfl⟩⟩
  have hne : S.Nonempty := ⟨2, ht⟩
  have hm := mem_filter.mp (S.max'_mem hne)
  obtain ⟨p,e,hp,he,hh⟩ := (isPrimePow_nat_iff _).mp hm.2
  refine ⟨S.max' hne,p,e,hp,he,hh,Nat.le_of_lt_succ (mem_range.mp hm.1),?_⟩
  exact fun Q hQ hQn => S.le_max' Q (mem_filter.mpr ⟨mem_range.mpr (by omega), hQ⟩)

def indices (n P : ℕ) : Finset ℕ :=
  (range P).filter fun k => n-P < k ∧ n.Coprime k

theorem mem_indices {n P k : ℕ} :
    k ∈ indices n P ↔ n-P < k ∧ k < P ∧ n.Coprime k := by
  simp only [indices, mem_filter, mem_range]
  tauto

def B₁ (n P : ℕ) := (indices n P).image (Nat.choose n)
def G (n P : ℕ) := (B₁ n P).gcd id
def δ (n P p q : ℕ) := (G n P).factorization q - (n*p).factorization q

theorem non_prime_power {n : ℕ} (hn : 2 < n) (hm : n % 4 = 2) : ¬ IsPrimePow n := by
  intro h
  obtain ⟨p,e,hp,he,heq⟩ := (isPrimePow_nat_iff n).mp h
  have hd : 2 ∣ p^e := by rw [heq]; omega
  have hp2 := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow hd)
  rw [hp2] at heq
  have h2 : 2 ≤ e := by
    by_contra! hh
    rw [show e = 1 by omega, pow_one] at heq
    omega
  have h4 : 4 ∣ n := heq ▸ Nat.pow_dvd_pow 2 h2
  omega

theorem top_bounds {e : ℕ} {es : List ℕ} (hg : Good (e :: es)) :
    2 < row (e :: es) ∧ 8 * 2^e ≤ row (e :: es) ∧ row (e :: es) + 4 < 2*(8*2^e) := by
  rw [Good] at hg
  have := Nat.pow_le_pow_right (n := 2) (by decide) hg.1
  rw [row_cons]
  omega

/-- The strict band contains an explicit coprime index. -/
theorem band_witness {n P : ℕ} (hn : n % 4 = 2) (hPn : P ≤ n) (hP : n+4 < 2*P) :
    n/2-2 ∈ indices n P := by
  let k := n/2-2
  have hv : k % 2 = 1 := by
    -- The argument below uses n≥6, which follows from P≤n in the application.
    unfold k
    omega
  rw [mem_indices]
  refine ⟨by omega, by omega, ?_⟩
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ k by omega)
  have h4 : Nat.Coprime 4 k := h2.pow_left 2
  have hd : Nat.gcd n k ∣ 4 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_left n k) ((Nat.gcd_dvd_right n k).mul_left 2)
    rwa [show n-2*k=4 by unfold k; omega] at h
  exact Nat.eq_one_of_dvd_coprimes h4 hd (Nat.gcd_dvd_right n k)

theorem valuation_product_bound {n p : ℕ} (hn : n % 4 = 2) (hp : p.Prime) :
    (n*p).factorization 2 ≤ 2 := by
  have hn' : n ≠ 0 := by omega
  have hlt : n.factorization 2 < 2 := by
    by_contra! h
    have h4 : 4 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn').mpr h
    omega
  have hle : p.factorization 2 ≤ 1 := by
    rw [hp.factorization]
    by_cases he : p = 2
    · simp [he]
    · simp [Ne.symm he]
  rw [Nat.factorization_mul hn' hp.ne_zero, Finsupp.add_apply]
  omega

/-- The exact counterexample property includes the existence of a maximum, every
representation of that maximum, nonemptiness, and the positive gcd. -/
def Counterexample (n : ℕ) : Prop :=
  2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧ 2 ∣ n ∧
  (∃ P p e, MaxPower n P p e) ∧
  ∀ P p e, MaxPower n P p e →
    n/2-2 ∈ indices n P ∧ 0 < G n P ∧ 32 ∣ G n P ∧
    (G n P).factorization 2 ≥ (n*p).factorization 2 + 3 ∧
    G n P ≠ n*p ∧ 3 ≤ δ n P p 2

theorem band_transfer {es : List ℕ} (hg : Good es) (hne : es ≠ [])
    (hi : ∀ k, 1 < k → k+1 < row es → Nat.Coprime (row es) k → 32 ∣ (row es).choose k) :
    Counterexample (row es) := by
  cases es with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨hn, hx, hxt⟩ := top_bounds hg
    have hm := row_congr_four (x::xs)
    have hnp := non_prime_power hn hm
    refine ⟨hn, Nat.even_iff.mpr (by omega), hnp, by omega, exists_maxPower _ hn.le, ?_⟩
    intro P p e hmax
    obtain ⟨hp,he,heq,hPn,hgreat⟩ := hmax
    have hlt : P < row (x::xs) := by
      refine lt_of_le_of_ne hPn ?_
      intro h
      exact hnp ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,heq.trans h⟩)
    have hprime : IsPrimePow (8*2^x : ℕ) := by
      refine (isPrimePow_nat_iff _).mpr ⟨2,3+x,Nat.prime_two,by omega,?_⟩
      rw [pow_add]; rfl
    have hlarge := hgreat _ hprime hx
    have hw := band_witness (P := P) hm hPn (by omega)
    have hGpos : 0 < G (row (x::xs)) P := by
      have hmem := Finset.mem_image_of_mem (Nat.choose (row (x::xs))) hw
      apply Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (f := id) hmem)
      exact Nat.choose_pos (by omega)
    have hGdvd : 32 ∣ G (row (x::xs)) P := by
      apply Finset.dvd_gcd
      intro a ha
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨h1,h2,h3⟩ := mem_indices.mp hk
      exact hi k (by omega) (by omega) h3
    have hv : 5 ≤ (G (row (x::xs)) P).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hGpos.ne').mp hGdvd
    have hb := valuation_product_bound hm hp
    refine ⟨hw,hGpos,hGdvd,by omega,?_,by unfold δ; omega⟩
    intro heq'
    rw [heq'] at hv
    omega
end Chung

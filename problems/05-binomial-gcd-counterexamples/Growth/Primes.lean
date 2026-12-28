import Chung.Base
import Mathlib.Data.Nat.Choose.Central

/-! A prime for which the powers of g take many distinct values.
The counting argument uses only the central binomial coefficient. -/
namespace Growth
open Finset

private theorem two_mul_le_pow (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

private theorem central_lower (n : ℕ) (hn : 0 < n) : 2^n ≤ n.centralBinom := by
  have h := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  rw [show 4 = (2:ℕ)*2 by decide, mul_pow] at h
  exact le_of_mul_le_mul_left
    (h.trans (Nat.mul_le_mul_right _ (two_mul_le_pow n))) (by positivity)

private theorem central_support {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : p ∣ n.centralBinom) : p ≤ 2*n := by
  have h1 : 1 ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mp (by simpa)
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := h1.trans Nat.factorization_choose_le_log
  simpa using (Nat.le_log_iff_pow_le hp.one_lt (by positivity : 2*n ≠ 0)).mp h2

private theorem central_upper {n u j : ℕ} (hn : 0 < n) (hu : 0 < u) (hj : 2*n = 2^j)
    (cover : ∀ p : ℕ, p.Prime → p ≤ 2*n → p ∣ u) :
    n.centralBinom ≤ u^j := by
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.factorization_le_iff_dvd (Nat.centralBinom_pos n).ne' (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hc : p ∣ n.centralBinom
    · have hv : 1 ≤ u.factorization p :=
        (hp.pow_dvd_iff_le_factorization hu.ne').mp
          (by rw [pow_one]; exact cover p hp (central_support hn hp hc))
      have hlog : Nat.log p (2*n) ≤ j := by
        apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
        calc
          _ ≤ p ^ Nat.log p (2*n) := Nat.pow_le_pow_left hp.two_le _
          _ ≤ 2*n := Nat.pow_log_le_self _ (by positivity)
          _ = _ := hj
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_pow, Finsupp.smul_apply,
        nsmul_eq_mul, Nat.cast_id]
      exact Nat.factorization_choose_le_log.trans <| hlog.trans (Nat.le_mul_of_pos_right _ hv)
    · rw [Nat.factorization_eq_zero_of_not_dvd hc]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_non_prime _ hp]; exact Nat.zero_le _

private def obstruction (g t : ℕ) : ℕ := g * ∏ i ∈ range t, (g^(i+1)-1)

private theorem obstruction_pos {g : ℕ} (hg : 1 < g) (t : ℕ) : 0 < obstruction g t := by
  refine Nat.mul_pos (by omega) <| Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr ?_)
  intro i _
  exact (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : i+1 ≠ 0) hg)).ne'

private theorem obstruction_le {g : ℕ} (hg : 1 < g) (t : ℕ) :
    obstruction g t ≤ g^(1+t*t) := by
  rw [pow_add, pow_one, pow_mul]
  apply Nat.mul_le_mul_left
  have h : (∏ i ∈ range t, (g^(i+1)-1)) ≤ ∏ _i ∈ range t, g^t := by
    apply prod_le_prod'
    intro i hi
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (mem_range.mp hi))
  simpa using h

private theorem exp_dominates {b : ℕ} (hb : 5 ≤ b) : b*b < 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    nlinarith

private theorem choose_scales {g b : ℕ} (hg : 1 < g) (hb : 80*g ≤ b) :
    let m := (2:ℕ)^b
    (g ^ (1+2*m^7*(2*m^7))) ^ (15*b+1) < 2^(m^15) := by
  intro m
  have hmp : 0 < m := by unfold m; positivity
  have hA : 1+2*m^7*(2*m^7) ≤ 5*m^14 := by
    have : 0 < m^14 := by positivity
    nlinarith
  have hB : 15*b+1 ≤ 16*b := by omega
  have hC : 80*g*b < m := (Nat.mul_le_mul_right _ hb).trans_lt (exp_dominates (by omega))
  have hE : g * ((1+2*m^7*(2*m^7)) * (15*b+1)) < m^15 := by
    calc
      _ ≤ g * (5*m^14 * (16*b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hA hB)
      _ = 80*g*b * m^14 := by ring
      _ < m * m^14 := Nat.mul_lt_mul_of_pos_right hC (by positivity)
      _ = _ := by ring
  rw [← pow_mul]
  calc
    _ ≤ (2^g)^((1+2*m^7*(2*m^7)) * (15*b+1)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) hE


/-- The first t powers are distinct in the prime field. We specify the
noncongruences directly to avoid depending on a primitive root theorem. -/
theorem prime_for_powers {g : ℕ} (hg : 1 < g) (K : ℕ) :
    ∃ p t : ℕ, p.Prime ∧ ¬ p ∣ g ∧ K < t ∧ p^7 < t^15 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ t → ¬ p ∣ (g^j-1) := by
  let b := 80*g + K
  let m := (2:ℕ)^b
  let t := 2*m^7
  let n := m^15
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < n := by unfold n; positivity
  have ht : K < t := by
    have h1 : K < m := lt_of_le_of_lt (by unfold b; omega) (Nat.lt_two_pow_self (n:=b))
    have h2 := Nat.le_self_pow (by decide : 7 ≠ 0) m
    unfold t
    omega
  have hx : 2*n = 2^(15*b+1) := by
    unfold n m
    rw [pow_succ 2 (15*b), ← pow_mul, mul_comm b 15, mul_comm]
  have hgap : (2*n)^7 < t^15 := by
    unfold n t
    rw [mul_pow 2 (m^15) 7, mul_pow 2 (m^7) 15, ← pow_mul m 15 7, ← pow_mul m 7 15, show 7*15=15*7 by decide]
    exact Nat.mul_lt_mul_of_pos_right (show (2:ℕ)^7 < 2^15 by decide) (by positivity)
  have hmiss : ¬ ∀ p : ℕ, p.Prime → p ≤ 2*n → p ∣ obstruction g t := by
    intro h
    have hlo := central_lower n hn
    have hhi := central_upper hn (obstruction_pos hg t) hx h
    have hu := Nat.pow_le_pow_left (obstruction_le hg t) (15*b+1)
    exact (not_lt_of_ge (hlo.trans (hhi.trans hu))) (choose_scales hg (by unfold b; omega))
  push_neg at hmiss
  obtain ⟨p,hp,hpn,hpU⟩ := hmiss
  refine ⟨p,t,hp,fun hd => hpU (dvd_mul_of_dvd_left hd _),ht,
    lt_of_le_of_lt (Nat.pow_le_pow_left hpn 7) hgap,?_⟩
  intro j hj hjt hd
  apply hpU
  apply dvd_mul_of_dvd_right
  apply dvd_trans hd
  have h : j-1 ∈ range t := mem_range.mpr (by omega)
  have hh := dvd_prod_of_mem (fun i => g^(i+1)-1) h
  dsimp only at hh
  rw [show j-1+1=j by omega] at hh
  exact hh

end Growth

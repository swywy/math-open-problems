import Growth.Ratio
/-! Growth of mixed, multiplicatively stable sumsets. -/
namespace Growth
open Finset
open scoped Pointwise NNRat
variable {p : ℕ} [Fact p.Prime] {H A B : Finset (ZMod p)}

private theorem pluennecke_nat (A : Finset (ZMod p)) (hB : B.Nonempty) :
    ((3:ℕ) • A - (3:ℕ) • A).card * B.card^5 ≤ (A+B).card^6 := by
  have hb : 0 < B.card := card_pos.mpr hB
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hB A 3 3
  rw [add_comm B A, show 3+3 = (6:ℕ) by decide, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h
  have hh : ((3:ℕ) • A - (3:ℕ) • A).card * B.card^6 ≤ (A+B).card^6 * B.card :=
    by exact_mod_cast h
  rw [show B.card^6 = B.card^5 * B.card by ring, ← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh hb

private theorem gain {p a b h d c j : ℕ} (hp : 2^30 < p) (hj : j ≤ 23)
    (ha : p^j ≤ a^30) (hb : p^j ≤ b^30) (hh : p^14 ≤ h^30)
    (hD : min p (a*h) ≤ 2*d) (hP : d*b^5 ≤ c^6) :
    p^(j+1) ≤ c^30 := by
  have hp' : 0 < p := by omega
  have h1 : p^(j+7) ≤ (min p (a*h))^30 := by
    rcases le_total p (a*h) with hle|hle
    · rw [min_eq_left hle]
      exact Nat.pow_le_pow_right hp' (by omega)
    rw [min_eq_right hle,mul_pow,pow_add]
    exact Nat.mul_le_mul ha ((Nat.pow_le_pow_right hp' (by decide : 7 ≤ 14)).trans hh)
  have h2 : p * (p^(j+1))^6 ≤ p * (c^30)^6 := by
    calc
      _ = p^(j+7) * (p^j)^5 := by
        rw [← pow_mul, ← pow_mul p j 5, ← pow_add, ← pow_succ', show (j+1)*6+1=(j+7)+j*5 by omega]
      _ ≤ (2*d)^30 * (b^30)^5 :=
        Nat.mul_le_mul (h1.trans (Nat.pow_le_pow_left hD _)) (Nat.pow_le_pow_left hb _)
      _ = 2^30 * (d*b^5)^30 := by
        rw [mul_pow 2 d 30, mul_pow d (b^5) 30, ← pow_mul b 30 5,
          ← pow_mul b 5 30, show 30*5 = 5*30 by decide, mul_assoc]
      _ ≤ p * (c^6)^30 := Nat.mul_le_mul hp.le (Nat.pow_le_pow_left hP _)
      _ = _ := by rw [← pow_mul c 6 30, ← pow_mul c 30 6, mul_comm 6 30]
  exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp (le_of_mul_le_mul_left h2 hp')

private theorem two_le_of_bound {p j a : ℕ} (hp : 2^30 < p) (hj : 0 < j)
    (ha : p^j ≤ a^30) : 1 < a := by
  by_contra! h
  have h1 := (Nat.le_self_pow hj.ne' p).trans (ha.trans (Nat.pow_le_pow_left h 30))
  rw [one_pow] at h1
  omega

theorem sum_growth (hp : 2^30 < p) (hh : p^14 ≤ H.card^30) (hst : Stable H A)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ 23)
    (ha : p^j ≤ A.card^30) (hb : p^j ≤ B.card^30) :
    p^(j+1) ≤ (A+B).card^30 := by
  have hD := triples_large hst (two_le_of_bound hp hj ha)
    (two_le_of_bound hp (by decide) hh)
  have hB : B.Nonempty := card_pos.mp (lt_trans zero_lt_one (two_le_of_bound hp hj hb))
  exact gain hp hj' ha hb hh hD (pluennecke_nat A hB)

theorem half_bound (hh : p^14 ≤ H.card^30) (hst : Stable H B)
    (ha : p^24 ≤ A.card^30) (hb : p^24 ≤ B.card^30) :
    p < 2*(A+B).card := by
  apply more_than_half hst
  apply lt_of_not_ge
  intro h
  have h1 := Nat.pow_le_pow_left h 30
  rw [mul_pow, mul_pow, ← pow_mul p 2 30] at h1
  have h2 := (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hh).trans h1
  rw [← pow_add, ← pow_add] at h2
  exact not_le.mpr (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by decide)) h2
end Growth

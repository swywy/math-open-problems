import Chung.Carries

/-! Certificate soundness. A pair (q,d) gives a divisor q and a period d of two
modulo q. Neither primality nor minimality of d is an assumption. -/
namespace Chung

abbrev Entry := ℕ × ℕ

def vec (es : List ℕ) (u : Entry) : List ℕ :=
  es.map fun e => 2 ^ (e % u.2) % u.1

def valid (M : ℕ) (es : List ℕ) (u : Entry) : Bool :=
  decide (1 < u.1) && (M % u.2 == 0) && (2 ^ u.2 % u.1 == 1) &&
    (mass (vec es u) % u.1 == 0)

def blocks (es cs : List ℕ) (u : Entry) : Bool :=
  value cs (vec es u) % u.1 == 0

def covered (es : List ℕ) (tab : List Entry) (cs : List ℕ) : Bool :=
  cs.all (· == 0) || cs.all (· == 8) || tab.any (blocks es cs)

theorem pow_period {q d M : ℕ} (hM : M % d = 0) (hq : 1 < q)
    (hpow : 2 ^ d % q = 1) (e t : ℕ) :
    2 ^ (e + M*t) ≡ 2 ^ (e % d) % q [MOD q] := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hM
  have he : e + M*t = e%d + d*(e/d + m*t) := by
    rw [hm, Nat.mul_add, ← add_assoc, Nat.mod_add_div, mul_assoc]
  have h : 2 ^ d ≡ 1 [MOD q] := by
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt hq]
  rw [he, pow_add, pow_mul]
  apply Nat.ModEq.trans (Nat.ModEq.mul_left _ (h.pow _))
  rw [one_pow, mul_one]
  exact (Nat.mod_modEq _ _).symm

theorem eval_period {q d M : ℕ} (hM : M % d = 0) (hq : 1 < q)
    (hpow : 2 ^ d % q = 1) (es cs : List ℕ) (t : ℕ) :
    row (es.map (· + M*t)) ≡ mass (vec es (q,d)) [MOD q] ∧
    lower cs (es.map (· + M*t)) ≡ value cs (vec es (q,d)) [MOD q] := by
  induction es generalizing cs with
  | nil => exact ⟨Nat.ModEq.rfl, by cases cs <;> exact Nat.ModEq.rfl⟩
  | cons e es ih =>
    have hh := pow_period hM hq hpow e t
    constructor
    · exact (ih []).1.add (hh.mul_left 8)
    · cases cs with
      | nil => exact Nat.ModEq.rfl
      | cons c cs => exact (ih cs).2.add (hh.mul_left c)

theorem blocked_non_coprime {es cs : List ℕ} {u : Entry} {M : ℕ}
    (hv : valid M es u = true) (hb : blocks es cs u = true) (t : ℕ) :
    ¬ Nat.Coprime (row (es.map (· + M*t))) (lower cs (es.map (· + M*t))) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  simp only [blocks, beq_iff_eq] at hb
  have ⟨hn, hk⟩ := eval_period hv.1.1.2 hv.1.1.1 hv.1.2 es cs t
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (Eq.trans hn hv.2))
    (Nat.dvd_of_mod_eq_zero (Eq.trans hk hb))
  intro h
  rw [h.gcd_eq_one, Nat.dvd_one] at hd
  omega

/-- A certificate actually controls every interior coprime binomial coefficient,
without the need to evaluate the largest prime power of the (enormous) row. -/
theorem all_interior {es : List ℕ} {M : ℕ} {tab : List Entry}
    (hg : gap es = true) (hv : tab.all (valid M es) = true)
    (hcov : (forms es.length 3).all (covered es tab) = true)
    (t k : ℕ) (hk : 1 < k) (hlt : k+1 < row (es.map (· + M*t)))
    (hcop : Nat.Coprime (row (es.map (· + M*t))) k) :
    32 ∣ (row (es.map (· + M*t))).choose k := by
  let as := es.map (· + M*t)
  change k+1 < row as at hlt
  change Nat.Coprime (row as) k at hcop
  have hle : k ≤ row as := by omega
  have hko : k % 2 = 1 := by
    have hn := row_congr_four as
    by_contra h
    have hd := Nat.dvd_gcd (show 2 ∣ row as by omega) (show 2 ∣ k by omega)
    rw [hcop.gcd_eq_one] at hd
    omega
  change 2^5 ∣ (row as).choose k
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos hle).ne']
  by_contra! h
  have hc := kummer_budget hle (row_congr_four as) hko (by omega)
  obtain ⟨cs, hcs, heq⟩ := low_form (good_shift hg (M*t)) hle hko le_rfl hc
  have hlen := forms_length hcs
  change cs.length = as.length at hlen
  change k = lower cs as at heq
  rw [List.length_map] at hcs
  have hs := List.all_eq_true.mp hcov cs hcs
  rw [covered, Bool.or_eq_true, Bool.or_eq_true] at hs
  rcases hs with (hz | he) | ht
  · have := lower_all_zero as hz
    omega
  · have := lower_all_eight hlen he
    omega
  · obtain ⟨u, hu, hb⟩ := List.any_eq_true.mp ht
    rw [heq] at hcop
    exact (blocked_non_coprime (List.all_eq_true.mp hv u hu) hb t) hcop

end Chung

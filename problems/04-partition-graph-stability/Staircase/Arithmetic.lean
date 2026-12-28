import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Numerical facts for both families. All indices, counts and weights are natural numbers. -/
namespace Staircase

/-- Staircase area. -/
def T (a : ℕ) := a * (a + 1) / 2

@[simp] lemma T_zero : T 0 = 0 := rfl

lemma twice_T (a : ℕ) : 2 * T a = a * (a + 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.mod_two_eq_zero_or_one a with h|h
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _

lemma T_succ (a : ℕ) : T (a+1) = T a + a + 1 := by
  nlinarith [twice_T a, twice_T (a+1)]

/-- The distinct-row sum from (1), evaluated with exact integer square root. -/
def rho (q : ℕ) := Nat.sqrt (4*q+1) - 1

lemma rho_bounds (q : ℕ) :
    (rho q + 1)^2 ≤ 4*q + 1 ∧ 4*q + 1 < (rho q + 2)^2 := by
  have h : 1 ≤ Nat.sqrt (4*q+1) := Nat.le_sqrt.mpr (by omega)
  have e : rho q + 1 = Nat.sqrt (4*q+1) := by unfold rho; omega
  constructor
  · rw [e, pow_two]
    exact Nat.le_sqrt.mp (le_refl _)
  · rw [show rho q + 2 = Nat.sqrt (4*q+1) + 1 from by omega]
    exact Nat.sqrt_lt'.mp (by omega)

lemma rho_eq {q t : ℕ} (h : (t+1)^2 ≤ 4*q+1) (g : 4*q+1 < (t+2)^2) :
    rho q = t := by
  rw [pow_two] at h
  have := Nat.le_sqrt.mpr h
  have := Nat.sqrt_lt'.mpr g
  unfold rho
  omega

lemma cost_ge {a b : ℕ} : (a+b+1)^2 ≤ 4*(T a+T b)+1 := by
  rcases le_total a b with h|h
  · nlinarith [twice_T a, twice_T b, Nat.mul_le_mul h h, Nat.mul_le_mul_left a h,
      Nat.mul_le_mul_right b h, Nat.sub_add_cancel h, sq_nonneg (b-a)]
  · nlinarith [twice_T a, twice_T b, Nat.mul_le_mul h h, Nat.mul_le_mul_left b h,
      Nat.mul_le_mul_right a h, Nat.sub_add_cancel h, sq_nonneg (a-b)]

lemma too_many {q a b : ℕ} (h : rho q < a+b) : q < T a + T b := by
  have hh : (rho q + 2)^2 ≤ (a+b+1)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have g := cost_ge (a:=a) (b:=b)
  have g' := (rho_bounds q).2
  omega

lemma slack_le {q a b u : ℕ} (p : a+b = rho q) (e : T a+T b+u = q) :
    u ≤ a ∧ u ≤ b := by
  have l := too_many (q:=q) (a:=a+1) (b:=b) (by omega)
  have r := too_many (q:=q) (a:=a) (b:=b+1) (by omega)
  rw [T_succ] at l r
  omega

def next (q : ℕ) := q + rho q + 2

@[simp] lemma rho_next (q : ℕ) : rho (next q) = rho q + 2 := by
  obtain ⟨h,g⟩ := rho_bounds q
  unfold next
  apply rho_eq <;> nlinarith

lemma shifted_positive {q a b : ℕ} (h : a+b = rho (next q))
    (e : T a + T b ≤ next q) : 0 < a ∧ 0 < b := by
  have h0 := too_many (q:=q) (a:=rho q + 1) (b:=0) (by omega)
  rw [T_zero] at h0
  have hf : next q < T (rho q + 2) := by rw [T_succ (rho q+1)]; unfold next; omega
  rw [rho_next] at h
  constructor
  · by_contra! hs
    rw [show b = rho q+2 by omega] at e
    omega
  · by_contra! hs
    rw [show a = rho q+2 by omega] at e
    omega

/-- A possible pair of staircase sizes in the union of a non-reference edge. -/
def Top (q m n : ℕ) := m+n = rho q + 1 ∧ T m + T n = q+1

lemma top_of_cost {q m n : ℕ} (h : rho q < m+n) (e : T m + T n ≤ q+1) :
    Top q m n := by
  have he := too_many h
  have s : m+n ≤ rho q+1 := by
    by_contra! g
    cases m with
    | succ m =>
      have := too_many (q:=q) (a:=m) (b:=n) (by omega)
      rw [T_succ] at e
      omega
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        have := too_many (q:=q) (a:=0) (b:=n) (by omega)
        rw [T_succ] at e
        omega
  exact ⟨by omega,by omega⟩

lemma top_balanced {q a b : ℕ} (h : Top q a b) : a ≤ b+1 ∧ b ≤ a+1 := by
  obtain ⟨p,e⟩ := h
  constructor
  · by_contra! g
    cases a with
    | zero => omega
    | succ a =>
      have l := too_many (q:=q) (a:=a) (b:=b+1) (by omega)
      rw [T_succ] at l e
      omega
  · by_contra! g
    cases b with
    | zero => omega
    | succ b =>
      have l := too_many (q:=q) (a:=a+1) (b:=b) (by omega)
      rw [T_succ] at l e
      omega

lemma noTop_next (q a b : ℕ) : ¬Top (next q) a b := by
  intro z
  have hh := top_balanced z
  obtain ⟨p,e⟩ := z
  rw [rho_next] at p
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have := too_many (q:=q) (a:=a) (b:=b) (by omega)
      rw [T_succ, T_succ] at e
      unfold next at e
      omega

def square (k h : ℕ) := k^2+h
def product (k h : ℕ) := k*(k+1)+h

lemma rho_square {k h : ℕ} (g : h ≤ k) : rho (square (k+1) h) = 2*k+1 := by
  unfold square; apply rho_eq <;> nlinarith

lemma rho_product {k h : ℕ} (g : h ≤ k) : rho (product k h) = 2*k := by
  unfold product; apply rho_eq <;> nlinarith

lemma next_square {k h : ℕ} (g : h ≤ k) :
    next (square (k+1) h) = square (k+2) h := by
  unfold next
  rw [rho_square g]
  unfold square; ring

lemma next_product {k h : ℕ} (g : h ≤ k) :
    next (product k h) = product (k+1) h := by
  unfold next
  rw [rho_product g]
  unfold product; ring

lemma top_square_iff (h a b : ℕ) :
    Top (square (h+1) h) a b ↔ (a = h+1 ∧ b = h+1) := by
  constructor
  · intro z
    have e := top_balanced z
    have s := z.1
    rw [rho_square le_rfl] at s
    omega
  · rintro ⟨rfl,rfl⟩
    unfold Top
    rw [rho_square le_rfl]
    unfold square
    constructor
    · omega
    · nlinarith [twice_T (h+1)]

lemma top_product_iff (h a b : ℕ) :
    Top (product h h) a b ↔ (a = h+1 ∧ b = h) ∨ (a = h ∧ b = h+1) := by
  constructor
  · intro z
    have e := top_balanced z
    have s := z.1
    rw [rho_product le_rfl] at s
    omega
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩) <;> subst a b <;> unfold Top <;> rw [rho_product le_rfl] <;>
      unfold product <;> constructor <;> nlinarith [twice_T (h+1),twice_T h]

end Staircase

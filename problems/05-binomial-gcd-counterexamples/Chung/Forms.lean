import Chung.Base

/-! Sparse rows and candidate lower indices. Exponents are in decreasing order.
The actual powers in the row are 2^(e+3). -/
namespace Chung

def mass : List ℕ → ℕ
  | [] => 2
  | x :: xs => mass xs + 8 * x

def value : List ℕ → List ℕ → ℕ
  | c :: cs, x :: xs => value cs xs + c * x
  | _, _ => 1

def row (es : List ℕ) : ℕ := mass (es.map (fun e => 2^e))
def lower (cs es : List ℕ) : ℕ := value cs (es.map (fun e => 2^e))

theorem row_cons (e : ℕ) (es : List ℕ) : row (e :: es) = row es + 8 * 2^e := rfl
theorem lower_cons (c e : ℕ) (cs es : List ℕ) :
    lower (c :: cs) (e :: es) = lower cs es + c * 2^e := rfl

theorem row_congr_four (es : List ℕ) : row es % 4 = 2 := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [row_cons]; omega

theorem row_lt_mono_shift (es : List ℕ) (x y : ℕ) (hxy : x < y) (hne : es ≠ []) :
    row (es.map (· + x)) < row (es.map (· + y)) := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, row_cons, row_cons]
    have h : row (es.map (· + x)) ≤ row (es.map (· + y)) := by
      by_cases hz : es = []
      · simp [hz]
      · exact (ih hz).le
    have := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.add_lt_add_left hxy e)
    omega

def Good : List ℕ → Prop
  | [] => True
  | e :: es => 4 ≤ e ∧ row es < 2^e ∧ Good es

def gap : List ℕ → Bool
  | [] => true
  | e :: es => decide (4 ≤ e) && (es.all fun a => decide (a+5 ≤ e)) && gap es

theorem good_shift {es : List ℕ} (hg : gap es = true) (x : ℕ) :
    Good (es.map (· + x)) := by
  induction es with
  | nil => exact True.intro
  | cons e es ih =>
    simp only [gap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
    have ht := ih hg.2
    rw [List.map_cons, Good]
    refine ⟨by omega, ?_, ht⟩
    cases es with
    | nil =>
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 4 ≤ e+x by omega)
      change 2 < 2^(e+x)
      omega
    | cons a as =>
      have hab := hg.1.2 a List.mem_cons_self
      rw [List.map_cons, Good] at ht
      rw [List.map_cons, row_cons]
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide)
        (show a+x+5 ≤ e+x by omega)
      rw [pow_add, show (2:ℕ)^5 = 32 by decide] at hpow
      omega

/-- Cost is the number of trailing binary cuts required for c/8. -/
def wt (c : ℕ) : ℕ :=
  if c = 0 ∨ c = 8 then 0 else if c = 4 then 1 else if c = 2 ∨ c = 6 then 2 else 3

/-- All strings of length h of cost at most b. -/
def forms : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | h+1, b => (List.range 9).flatMap fun c =>
    if wt c ≤ b then (forms h (b-wt c)).map (c :: ·) else []

theorem forms_cons {c h b : ℕ} {cs : List ℕ} (hc : c ≤ 8)
    (hb : wt c ≤ b) (hs : cs ∈ forms h (b-wt c)) : c :: cs ∈ forms (h+1) b := by
  rw [forms]
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), ?_⟩
  rw [if_pos hb]
  exact List.mem_map.mpr ⟨cs, hs, rfl⟩

theorem forms_length {h b : ℕ} {cs : List ℕ} (hs : cs ∈ forms h b) :
    cs.length = h := by
  induction h generalizing b cs with
  | zero =>
    simp only [forms, List.mem_singleton] at hs
    simp [hs]
  | succ h ih =>
    rw [forms] at hs
    obtain ⟨c, _, hv⟩ := List.mem_flatMap.mp hs
    split at hv
    · obtain ⟨ds, hd, rfl⟩ := List.mem_map.mp hv
      rw [List.length_cons, ih hd]
    · contradiction

theorem lower_all_zero {cs : List ℕ} (es : List ℕ) (hz : cs.all (· == 0) = true) :
    lower cs es = 1 := by
  induction cs generalizing es with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
    cases es with
    | nil => rfl
    | cons e es => rw [lower_cons, hz.1, zero_mul, add_zero, ih es hz.2]

theorem lower_all_eight {cs es : List ℕ} (hl : cs.length = es.length)
    (hz : cs.all (· == 8) = true) : lower cs es + 1 = row es := by
  induction cs generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es => simp at hl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
    cases es with
    | nil => simp at hl
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have := ih hl hz.2
      rw [lower_cons, row_cons, hz.1]
      omega

end Chung

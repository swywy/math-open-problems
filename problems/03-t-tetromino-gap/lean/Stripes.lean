import Ternary

/-! Parallel sets of nonnegative integers, stored literally as the set bits of
    a natural number. A stripe mask selects one ternary digit at all positions. -/
namespace Strip

def has (s i : Nat) : Prop := s.testBit i = true

theorem hor (x y i : Nat) : has (x ||| y) i ↔ has x i ∨ has y i := by
  simp [has,Nat.testBit_or]

theorem hand (x y i : Nat) : has (x &&& y) i ↔ has x i ∧ has y i := by
  simp [has,Nat.testBit_and]

theorem hshr (x d i : Nat) : has (x >>> d) i ↔ has x (d+i) := by
  simp [has,Nat.testBit_shiftRight]

theorem hshl (x d i : Nat) : has (x <<< d) i ↔ d ≤ i ∧ has x (i-d) := by
  simp [has,Nat.testBit_shiftLeft]

theorem hisol (x d i : Nat) : has (x <<< d) i ↔ ∃ j, has x j ∧ i=j+d := by
  rw [hshl];constructor
  · rintro ⟨h,e⟩;exact ⟨i-d,e,by omega⟩
  · rintro ⟨j,e,rfl⟩;simp [e]

theorem no_zero (i : Nat) : ¬has 0 i := by simp [has]

theorem singleton (s i : Nat) : has (1 <<< s) i ↔ i=s := by
  simp [has,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

def ones (len : Nat) : Nat := (1 <<< len)-1

theorem hones (len i : Nat) : has (ones len) i ↔ i<len := by
  simp [has,ones,Nat.shiftLeft_eq]

theorem shr_small {v d : Nat} (e : v >>> d=0) {i : Nat} (a : has v i) :
    i<d := by
  apply Nat.lt_of_not_ge
  intro z
  have q : has (v >>> d) (i-d) := (hshr ..).mpr (by rwa [Nat.add_sub_of_le z])
  rw [e] at q
  exact no_zero _ q

theorem cover_bit {x y : Nat} (e : x &&& y=x) {i : Nat} (b : has x i) :
    has y i := ((hand x y i).mp (e.symm ▸ b)).2

def stripe (r v : Nat) : Nat → Nat
  | 0 => ones (3^r) <<< (v*3^r)
  | k+1 =>
    let s := stripe r v k
    let d := 3^(r+1+k)
    s ||| (s <<< d) ||| (s <<< (2*d))

theorem stripe_base (r v i : Nat) (hv : v < 3) :
    has (stripe r v 0) i ↔ i < 3^(r+1) ∧ digit i r = v := by
  rw [stripe,hshl,hones,Nat.pow_succ,digit]
  have hp := ppos r
  constructor
  · rintro ⟨l,u⟩
    have a : i < (v+1)*3^r := by rw [Nat.succ_mul];omega
    have z := Nat.mul_le_mul_right (3^r) (show v+1≤3 by omega)
    rw [Nat.div_eq_of_lt_le l a,Nat.mod_eq_of_lt hv]
    omega
  · rintro ⟨b,d⟩
    have hi := Nat.div_lt_of_lt_mul b
    rw [Nat.mod_eq_of_lt hi] at d
    subst v
    have e := Nat.div_add_mod i (3^r)
    rw [Nat.mul_comm] at e
    have f := Nat.mod_lt i hp
    omega

theorem stripe_ok (r v k i : Nat) (hv : v < 3) :
    has (stripe r v k) i ↔ i < 3^(r+1+k) ∧ digit i r = v := by
  induction k generalizing i with
  | zero => exact stripe_base r v i hv
  | succ k ih =>
    let d := 3^(r+1+k)
    have ha : ∀ x, d ≤ x → digit (x-d) r = digit x r := by
      intro x hx
      have eq := digit_add_hi (show r < r+1+k by omega) (x-d) 1
      rw [Nat.one_mul,show 3^(r+1+k)=d from rfl,Nat.sub_add_cancel hx] at eq
      exact eq.symm
    have hb : ∀ x, 2*d ≤ x → digit (x-2*d) r = digit x r := by
      intro x hx
      have eq := digit_add_hi (show r < r+1+k by omega) (x-2*d) 2
      rw [show 3^(r+1+k)=d from rfl,Nat.sub_add_cancel hx] at eq
      exact eq.symm
    rw [stripe,hor,hor,hshl,hshl,ih,ih,ih,← Nat.add_assoc (r+1) k 1,Nat.pow_succ]
    change ((i<d ∧ digit i r=v ∨ d≤i ∧ i-d<d ∧ digit (i-d) r=v) ∨
      2*d≤i ∧ i-2*d<d ∧ digit (i-2*d) r=v) ↔ i<d*3 ∧ digit i r=v
    by_cases h₁ : d ≤ i
    · rw [ha _ h₁]; by_cases h₂ : 2*d ≤ i
      · rw [hb _ h₂];omega
      · omega
    · omega

def cap (h : Nat) : Nat := 3^(h+2)

def mask (h r v : Nat) : Nat := stripe r v (h+1-r)

theorem mask_ok {h r v : Nat} (hr : r<h) (hv : v<3) {i : Nat} (hi : i<cap h) :
    has (mask h r v) i ↔ digit i r=v := by
  rw [mask,stripe_ok r v _ _ hv,show r+1+(h+1-r)=h+2 by omega]
  exact and_iff_right hi
end Strip

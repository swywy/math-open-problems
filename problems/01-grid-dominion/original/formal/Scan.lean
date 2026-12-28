import Energy

/-! Kernel-friendly finite checker. All natural-number reductions used
below are justified by the independent bridge in Reflection.lean. -/

namespace Grid.Energy

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

theorem allBelow_spec {f : Nat → Bool} {n : Nat} (h : allBelow f n = true) :
    ∀ i, i<n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    intro i hi
    by_cases e : i=n
    · subst i; exact h.1
    · exact ih h.2 i (by omega)

def gap (m x : Nat) := 2^m-1 - (x ||| ((x<<<1) % 2^m) ||| (x>>>1))
def mass (pops y : Nat) := (pops >>> (4*y)) % 16

def checkRow (m p q a b pops x : Nat) := allBelow (fun u =>
    let h := getByte m a x u
    if h == 0 then true
    else allBelow (fun y =>
      if (u &&& (2^m-1-y)) == 0 then
        let v := gap m y &&& (2^m-1-x)
        let k := getByte m b y v
        k != 0 && decide (k+q ≤ h+p*mass pops y)
      else true) (2^m)) (2^m)

def Segment (f : Nat → Bool) (a b : Nat) := ∀ x, a ≤ x → x < b → f x = true

theorem interval (f : Nat → Bool) (a b : Nat)
    (h : allBelow (fun j => f (a+j)) (b-a) = true) : Segment f a b := by
  intro x hx hx'
  have g := allBelow_spec h (x-a) (by omega)
  simpa only [Nat.add_sub_of_le hx] using g

theorem join {f : Nat → Bool} {a b c : Nat}
    (h : Segment f a b) (g : Segment f b c) : Segment f a c := by
  intro x l r
  by_cases e : x < b
  · exact h _ l e
  · exact g _ (Nat.le_of_not_lt e) r

def Rows {m : Nat} (p q pops : Nat) (A B : Pot m) :=
  Segment (checkRow m p q A.code B.code pops) 0 (2^m)

end Grid.Energy

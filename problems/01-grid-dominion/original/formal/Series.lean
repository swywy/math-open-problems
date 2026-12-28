import Linear

/-! Ordinary generating functions as coefficient identities over the integers.
Polynomials are in ascending degree order. No convergence hypothesis is needed. -/
namespace Grid.Exact

def coefficient : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | a :: _, f, 0 => a * f 0
  | a :: d, f, n+1 => a * f (n+1) + coefficient d f n

def nth (u : List Int) (n : Nat) := u[n]?.getD 0

structure Formula where
  r : Nat
  num : List Int
  den : List Int
  deriving Repr

def Valid (m p : Nat) (row : Formula) : Prop :=
  row.den.head? = some 1 ∧
  ∀ n, coefficient row.den (fun j => (zeta m (row.r+p*j) : Int)) n = nth row.num n

def Law (l : List Int) (u : Nat) (f : Nat → Int) :=
  ∀ n : Nat, u ≤ n → linear l (fun i => f (n+i)) = 0

variable {l : List Int} {u m p q b r : Nat} {f : Nat → Int}

theorem residue_law (h : VectorLaw m p q b l) (hu : b ≤ r+p*u) :
    Law l u (fun i => (zeta m (r+p*i) : Int)) := by
  intro n hn
  have hm := Nat.mul_le_mul_left p hn
  have h' := count_law h (r+p*n) (by omega)
  simpa only [Nat.mul_add,Nat.add_assoc] using h'

theorem filtered (h : Law l u f) (d : List Int) :
    Law l (u+d.length) (coefficient d f) := by
  induction d with
  | nil =>
    intro n _
    exact linear_zero _
  | cons a d ih =>
    intro n hn
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ j =>
      have e (i : Nat) : coefficient (a::d) f (j.succ + i) =
          a*f (j.succ + i) + coefficient d f (j+i) := by
        rw [Nat.succ_add,coefficient]
      simp only [e]
      rw [linear_add, linear_scale, h _ (by omega), ih _ (by omega)]
      simp

/-- A monic forward relation forces the product to have no further terms. -/
theorem forcing (h : Law (1::l) u f) (num : List Int)
    (len : num.length ≤ u)
    (base : ∀ j, j < u+l.length → f j = nth num j) : ∀ j, f j = nth num j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases early : j < u+l.length
    · exact base _ early
    let a := j-l.length
    have ja : a+l.length = j := by dsimp [a]; omega
    have ua : u ≤ a := by omega
    have e := h a ua
    have reczero : linear l (fun i => f (a+i)) = 0 := by
      refine Eq.trans (linear_congr (g := fun _ => 0) l ?_) (linear_zero l)
      intro i hi
      rw [ih (a+i) (by omega),nth,List.getElem?_eq_none (by omega)]
      rfl
    rw [linear,Int.one_mul,ja,reczero,Int.add_zero] at e
    rw [e,nth,List.getElem?_eq_none (by omega)]
    rfl

theorem formula (h : VectorLaw m p q b (1::l)) (row : Formula)
    (hu : b ≤ row.r+p*u) (head : row.den.head? = some 1)
    (len : row.num.length ≤ u+row.den.length)
    (base : ∀ j, j < u+row.den.length+l.length →
      coefficient row.den (fun i => (zeta m (row.r+p*i) : Int)) j = nth row.num j) :
    Valid m p row :=
  ⟨head, forcing (filtered (residue_law h hu) row.den) row.num len base⟩

#print axioms formula
end Grid.Exact

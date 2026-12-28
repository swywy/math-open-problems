import Std

/-!
A subset of the m-by-n grid is a list of n masks of width m.
Rows are numbered 0,...,m-1. getLsbD returns false outside the mask.
The empty list and the zero ghost columns handle both ends of a strip.
-/

namespace Grid

abbrev Word (m : Nat) := List (BitVec m)
abbrev State (m : Nat) := BitVec m × BitVec m

variable {m : Nat}

def pop (x : BitVec m) : Nat := (List.range m).countP x.getLsbD

def weight : Word m → Nat
  | [] => 0
  | x :: w => pop x + weight w

/-- Direct five-position domination test on the current column. -/
def covers (left x right : BitVec m) : Prop :=
  ∀ i : Nat, i < m →
    (x.getLsbD i || (decide (0 < i) && x.getLsbD (i-1)) ||
      x.getLsbD (i+1) || left.getLsbD i || right.getLsbD i) = true

def fits (left : BitVec m) : Word m → Prop
  | [] => True
  | x :: w => covers left x (w.headD 0) ∧ fits x w

def dominates (w : Word m) : Prop := fits 0 w

/-- The exact graph claim. There is a nonempty, duplicate-free list of all
dominating words of weight g, and no dominating word has smaller weight. -/
def Dominion (m n g z : Nat) : Prop :=
  (∀ w : Word m, w.length = n → dominates w → g ≤ weight w) ∧
  0 < z ∧ ∃ a : List (Word m), a.Nodup ∧ a.length = z ∧
    ∀ w : Word m, w ∈ a ↔ w.length = n ∧ dominates w ∧ weight w = g

def vertical (x : BitVec m) := x ||| (x <<< 1) ||| (x >>> 1)
def holes (x r : BitVec m) := (~~~vertical x) &&& (~~~r)

def boundary : Word m → State m
  | [] => (0,0)
  | x :: w => (x, holes x (w.headD 0))

def internal : Word m → Prop
  | [] => True
  | x :: w => fits x w

def possible (s : State m) : Prop := s.2 &&& vertical s.1 = 0
def link (s t : State m) : Prop :=
  s.2 &&& (~~~t.1) = 0 ∧ holes t.1 s.1 = t.2

instance (s : State m) : Decidable (possible s) := by unfold possible; infer_instance
instance (s t : State m) : Decidable (link s t) := by unfold link; infer_instance

theorem covers_iff (l x r : BitVec m) :
    covers l x r ↔ holes x r &&& (~~~l) = 0 := by
  have hb (i : Nat) (h : i < m) :
      (holes x r &&& (~~~l)).getLsbD i = false ↔
      (x.getLsbD i || (decide (0 < i) && x.getLsbD (i-1)) ||
       x.getLsbD (i+1) || l.getLsbD i || r.getLsbD i) = true := by
    have hi : (!decide (i < 1)) = decide (0 < i) := by apply Bool.eq_iff_iff.mpr; simp; omega
    simp only [holes, vertical, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      hi, show 1+i = i+1 from Nat.add_comm 1 i, decide_eq_true h, Bool.true_and]
    generalize x.getLsbD i = a
    generalize x.getLsbD (i-1) = b
    generalize x.getLsbD (i+1) = c
    generalize l.getLsbD i = d
    generalize r.getLsbD i = e
    generalize decide (0 < i) = f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  constructor
  · intro hc
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    apply Eq.trans _ (BitVec.getLsbD_zero (w:=m) (i:=i)).symm
    exact (hb i hi).mpr (hc i hi)
  · intro h i hi
    apply (hb i hi).mp
    rw [h]; exact BitVec.getLsbD_zero (w:=m) (i:=i)

theorem boundary_possible (w : Word m) : possible (boundary w) := by
  cases w with
  | nil => simp [possible, boundary]
  | cons x r =>
    change ((~~~vertical x) &&& (~~~r.headD 0)) &&& vertical x = 0
    rw [BitVec.and_comm _ (vertical x), ← BitVec.and_assoc, BitVec.and_not_self]
    simp

theorem boundary_head (w : Word m) : (boundary w).1 = w.headD 0 := by
  cases w <;> rfl

theorem fits_iff (l : BitVec m) (w : Word m) :
    fits l w ↔ internal w ∧ (boundary w).2 &&& (~~~l) = 0 := by
  cases w with
  | nil => simp [fits, internal, boundary]
  | cons x r => simp only [fits, internal, boundary, covers_iff, and_comm]

theorem dominates_iff (w : Word m) :
    dominates w ↔ internal w ∧ (boundary w).2 = 0 := by
  unfold dominates
  rw [fits_iff]
  simp

theorem extend_iff (x : BitVec m) (w : Word m) (t : State m) :
    internal (x :: w) ∧ boundary (x :: w) = t ↔
    x = t.1 ∧ internal w ∧ link (boundary w) t := by
  rcases t with ⟨a,b⟩
  change fits x w ∧ (x, holes x (w.headD 0)) = (a,b) ↔ _
  rw [fits_iff]
  simp only [Prod.mk.injEq, link, boundary_head]
  constructor
  · rintro ⟨⟨h,g⟩, rfl, e⟩
    exact ⟨rfl,h,g,e⟩
  · rintro ⟨rfl,h,g,e⟩
    exact ⟨⟨h,g⟩,rfl,e⟩

end Grid

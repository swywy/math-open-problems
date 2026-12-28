import Staircase
/- Independent spelling of the statement for a definitional equality audit.
   This file is checked after the proof and is not imported into it. -/
open scoped symmDiff
namespace Specification

def X (q : ℕ) := {p : YoungDiagram × YoungDiagram //
  p.1.cells.card + p.2.cells.card = q ∧
  p.1.rowLens.toFinset.card + p.2.rowLens.toFinset.card = Nat.sqrt (4*q+1) - 1}

def graph (q : ℕ) : SimpleGraph (X q) where
  Adj p r := (p.val.1.cells ∆ r.val.1.cells).card +
             (p.val.2.cells ∆ r.val.2.cells).card = 2
  symm := (Staircase.H q).symm
  loopless := (Staircase.H q).loopless

example (q : ℕ) : X q = Staircase.V q := rfl
example (q : ℕ) : graph q = Staircase.H q := rfl
example (q : ℕ) : Finite (X q) := inferInstanceAs (Finite (Staircase.V q))

noncomputable def count (q : ℕ) : ℕ := Nat.card (graph q).edgeSet

/-- This typechecks with no rewriting, extra hypotheses or transfer lemma. -/
theorem literal :
    (∀ h k l : ℕ, h+2 ≤ k → h+2 ≤ l → Nonempty ((graph (k^2+h)).Iso (graph (l^2+h)))) ∧
    (∀ h k l : ℕ, h+1 ≤ k → h+1 ≤ l →
      Nonempty ((graph (k*(k+1)+h)).Iso (graph (l*(l+1)+h)))) ∧
    (∀ h : ℕ, count ((h+1)^2+h) - count ((h+2)^2+h) = 2*h^2+h+1) ∧
    (∀ h : ℕ, 1 ≤ h →
      count (h*(h+1)+h) - count ((h+1)*(h+2)+h) = 4*h^2-2*h+2) :=
  Staircase.conjecture_6_1

theorem square_integer (h : ℕ) :
    (count ((h+1)^2+h) : ℤ) - count ((h+2)^2+h) = 2*(h:ℤ)^2+h+1 := by
  have b : count ((h+1)^2+h) = count ((h+2)^2+h) + (2*h^2+h+1) :=
    Staircase.square_balance h
  rw [b]; push_cast; ring

theorem product_integer (h : ℕ) (hh : 1 ≤ h) :
    (count (h*(h+1)+h) : ℤ) - count ((h+1)*(h+2)+h) = 4*(h:ℤ)^2-2*h+2 := by
  have b : count (h*(h+1)+h) + 2*h = count ((h+1)*(h+2)+h) + (4*h^2+2) :=
    Staircase.product_balance h hh
  have e := congrArg (fun x : ℕ => (x:ℤ)) b
  dsimp at e
  push_cast at e
  linarith

theorem sharp_square (h : ℕ) :
    ¬Nonempty ((graph ((h+1)^2+h)).Iso (graph ((h+2)^2+h))) := by
  rintro ⟨e⟩
  have b := literal.2.2.1 h
  have he : count ((h+1)^2+h) = count ((h+2)^2+h) := Nat.card_congr e.mapEdgeSet
  omega

theorem sharp_product (h : ℕ) (hh : 1 ≤ h) :
    ¬Nonempty ((graph (h*(h+1)+h)).Iso (graph ((h+1)*(h+2)+h))) := by
  rintro ⟨e⟩
  have b := literal.2.2.2 h hh
  have he : count (h*(h+1)+h) = count ((h+1)*(h+2)+h) := Nat.card_congr e.mapEdgeSet
  omega

#print axioms literal
#print axioms square_integer
#print axioms product_integer
#print axioms sharp_square
#print axioms sharp_product
end Specification

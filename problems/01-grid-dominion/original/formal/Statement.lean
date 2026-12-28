import Coordinates

/-! Public statements and semantic audit. This module deliberately imports only
the kernel route. It can be run after building Coordinates.lean. -/
#print Grid.Coordinates.Selection
#print Grid.Coordinates.inside
#print Grid.Coordinates.covered
#print Grid.Coordinates.dominating
#print Grid.Coordinates.vertices
#print Grid.Coordinates.card
#print Grid.Coordinates.Result
#check Grid.Coordinates.conjecture1
#check Grid.classification5
#check Grid.classification6
#check Grid.classification7
#print axioms Grid.Coordinates.conjecture1
#print axioms Grid.conjecture1
#print axioms Grid.classification5
#print axioms Grid.classification6
#print axioms Grid.classification7

open Grid.Coordinates in
example (k : Nat) (hk : 1 ≤ k) :
    Result 5 (5*k+1) (6*k+2) (if k=1 then 13 else 8) ∧
    Result 6 (7*k+1) (10*k+2) 2 ∧ Result 7 (3*k+1) (5*k+2) 2 :=
  Grid.Coordinates.conjecture1 k hk

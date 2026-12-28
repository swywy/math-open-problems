import Lean
import Checkpoints

/-! Untrusted witness generator. It supplies only ordinary Nat literals.
    Each block equality is proved again by kernel reduction in Eleven.
    No native decision procedure or external oracle contributes a proof. -/
namespace Strip.Hints
open Lean Elab Term

def snapshots : Array Nat := Id.run do
  let mut out := #[]
  let mut val := wide11.stream 0
  for n in [:87] do
    out := out.push val.board.main
    val := wide11.next n val
  return out

private initialize cache : IO.Ref (Option (Array Nat)) ← IO.mkRef none

elab "frontier11% " k:num : term => do
  let xs ← match ← cache.get with
    | some v => pure v
    | none => do
      let v := snapshots
      cache.set (some v)
      pure v
  let some x := xs[k.getNat]? | throwError "invalid witness index"
  return mkRawNatLit x

end Strip.Hints

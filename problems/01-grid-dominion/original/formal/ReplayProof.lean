import Lean.Replay

/-! Optional audit of a single freshly built module in a new process.
Keeping module boundaries preserves private names and bounds peak memory.
Check.py invokes this on all modules in the coordinate theorem's proof. -/

open Lean

def main (args : List String) : IO Unit := do
  let [arg] := args | throw <| IO.userError "one project module expected"
  let mod := Name.mkSimple arg
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := mod}] {}
  let some i := full.header.moduleNames.idxOf? mod | throw <| IO.userError "module not found"
  let data := full.header.moduleData[i]!
  let mut entries : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    if !ci.isUnsafe && !ci.isPartial then
      if ci.isAxiom then throw <| IO.userError s!"unexpected new axiom {ci.name}"
      let uses := ci.getUsedConstantsAsSet
      if uses.contains `sorryAx || uses.contains `Lean.ofReduceBool then
        throw <| IO.userError s!"unexpected computational axiom in {ci.name}"
      entries := entries.insert ci.name ci
  let env ← importModules data.imports {}
  let checked ← env.replay entries
  for (n,_) in entries.toList do
    unless checked.contains n do
      throw <| IO.userError s!"declaration missing from replay {n}"
  IO.println s!"Replayed {mod} ({entries.size} safe declarations)"
  for name in [`Grid.conjecture1, `Grid.Coordinates.conjecture1,
      `Grid.classification5, `Grid.classification6, `Grid.classification7] do
    if entries.contains name then IO.println s!"Kernel replay PASS {name}"

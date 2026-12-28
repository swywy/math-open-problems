import Lean
/-! Recheck project declarations in an environment containing just its imported
dependencies. This file is an audit tool, not part of any proof. -/
open Lean

def partOfProof (n : Name) : Bool := (`Growth).isPrefixOf n || (`Chung).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Growth }] {} 0
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut nmods := 0
  let mut skipped := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if partOfProof mod then
      nmods := nmods + 1
      IO.println s!"project module {mod}: {data.constants.size} declarations"
      for imp in data.imports do
        unless partOfProof imp.module do
          unless imports.any (fun i => i.module == imp.module) do
            imports := imports.push imp
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          IO.println s!"  excluded {ci.name} (unsafe={ci.isUnsafe}, partial={ci.isPartial})"
          skipped := skipped + 1
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"project axiom {ci.name}"
        decls := decls.insert ci.name ci
  IO.println s!"modules={nmods}, external direct imports={imports.size}, safe={decls.size}, unsafe/partial skipped={skipped}"
  let dst ← importModules imports {} 0
  for (name,_) in decls do
    if dst.contains name then throw <| IO.userError s!"already in baseline: {name}"
  -- Keep the checked kernel environment at each module boundary. A new
  -- elaborator wrapper avoids clashes between generated private names from
  -- separate modules whose normalized (shortened) names coincide. No name
  -- is changed, and no original project module is imported into this state.
  let mut checked := dst.toKernelEnv
  let mut replayed := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if partOfProof mod then
      let mut block : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if (checked.find? ci.name).isSome then
          throw <| IO.userError s!"duplicate full name: {ci.name}"
        block := block.insert ci.name ci
      let step ← Environment.replay block (Environment.ofKernelEnv checked)
      checked := step.toKernelEnv
      replayed := replayed + block.size
      IO.println s!"replayed module {mod}: {block.size} safe declarations"
  unless replayed == decls.size do throw <| IO.userError "replay count mismatch"
  for (name,ci) in decls do
    let some ci' := checked.find? name | throw <| IO.userError s!"lost: {name}"
    unless ci'.type == ci.type && ci'.value? == ci.value? do
      throw <| IO.userError s!"type or value changed: {name}"
  IO.println s!"Rechecked all types and values against the input under their full names."
  for name in [`Growth.unbounded, `Growth.infinitely_many, `Growth.unbounded_excess, `Growth.original,
      `Growth.first_width, `Growth.baseline_dvd,
      `Growth.prime_for_powers, `Growth.mixed_cosets, `Growth.build_row, `Growth.low_form] do
    unless decls.contains name && (checked.find? name).isSome do
      throw <| IO.userError s!"missing target {name}"
    IO.println s!"checked: {name}"
  IO.println s!"Lean kernel replay PASS: {decls.size} safe declarations, no project axioms."

import Lean
/-! Recheck project declarations in an environment containing just its imported
dependencies. This file is an audit tool, not part of any proof. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Chung }] {} 0
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut nmods := 0
  let mut skipped := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Chung).isPrefixOf mod then
      nmods := nmods + 1
      IO.println s!"project module {mod}: {data.constants.size} declarations"
      for imp in data.imports do
        unless (`Chung).isPrefixOf imp.module do
          unless imports.any (fun i => i.module == imp.module) do
            imports := imports.push imp
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped + 1
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"project axiom {ci.name}"
        decls := decls.insert ci.name ci
  IO.println s!"modules={nmods}, external direct imports={imports.size}, safe={decls.size}, unsafe/partial skipped={skipped}"
  let dst ← importModules imports {} 0
  for (name,_) in decls do
    if dst.contains name then throw <| IO.userError s!"already in baseline: {name}"
  let rebuilt ← Environment.replay decls dst
  for (name,_) in decls do
    if !rebuilt.contains name then throw <| IO.userError s!"lost: {name}"
  for name in [`Chung.interior, `Chung.family_counterexample, `Chung.family_not_special,
      `Chung.infinitely_many, `Chung.refute_bound] do
    unless decls.contains name && rebuilt.contains name do
      throw <| IO.userError s!"missing target {name}"
    IO.println s!"checked: {name}"
  IO.println s!"Lean kernel replay PASS: {decls.size} safe declarations, no project axioms."

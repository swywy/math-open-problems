import Lean

/- This standalone executable is never imported by the mathematics.
   Kernel.Environment keeps private declarations in their original namespaces.
   Checking declarations one by one here avoids flattening the private names
   of unrelated imported modules into a single elaborator namespace. -/
open Lean

namespace Verify

def fetch (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw (IO.userError s!"Missing declaration: {n}")
  if c.isUnsafe || c.isPartial then throw (IO.userError s!"Unsafe or partial declaration: {n}")
  return c

def submit (dst : IO.Ref Kernel.Environment) (decl : Declaration) : IO Unit := do
  match (← dst.get).addDeclCore 0 decl none with
  | .error err => throw (IO.userError (← err.toMessageData {} |>.toString))
  | .ok next => dst.set next

/-- Recursively send every dependency to a new, initially empty kernel. Inductives
    are submitted in blocks. The kernel regenerates their constructors and recursors. -/
partial def visit (src : Kernel.Environment) (dst : IO.Ref Kernel.Environment)
    (name : Name) : IO Unit := do
  if ((← dst.get).find? name).isSome then return
  let ci ← fetch src name
  match ci with
  | .quotInfo _ =>
    visit src dst `Eq
    submit dst .quotDecl
  | .ctorInfo ctor => visit src dst ctor.induct
  | .recInfo recInfo =>
    for ind in recInfo.all do visit src dst ind
  | .inductInfo ind =>
    let mut types : List InductiveType := []
    for n in ind.all do
      let v := (← fetch src n).inductiveVal!
      for d in v.type.getUsedConstantsAsSet do
        if !ind.all.contains d then visit src dst d
      let mut ctors : List Constructor := []
      for k in v.ctors do
        let c ← fetch src k
        for d in c.type.getUsedConstantsAsSet do
          if !ind.all.contains d then visit src dst d
        ctors := ⟨k,c.type⟩ :: ctors
      types := ⟨n,v.type,ctors.reverse⟩ :: types
    submit dst (.inductDecl ind.levelParams ind.numParams types.reverse false)
  | _ =>
    for d in ci.getUsedConstantsAsSet do visit src dst d
    match ci with
    | .thmInfo v => submit dst (.thmDecl v)
    | .defnInfo v => submit dst (.defnDecl v)
    | .opaqueInfo v => submit dst (.opaqueDecl v)
    | .axiomInfo v =>
      if ![`propext,`Classical.choice,`Quot.sound].contains name then
        throw (IO.userError s!"Unexpected axiom: {name}")
      IO.println s!"Permitted axiom: {name}"
      submit dst (.axiomDecl v)
    | _ => throw (IO.userError s!"Unhandled constant: {name}")
  if ((← dst.get).find? name).isNone then throw (IO.userError s!"Not regenerated: {name}")

def compareEntry (src : Kernel.Environment) (c : ConstantInfo) : IO Unit := do
  let orig ← fetch src c.name
  if c.type != orig.type || c.levelParams != orig.levelParams ||
      c.value? (allowOpaque := true) != orig.value? (allowOpaque := true) then
    throw (IO.userError s!"Type or body mismatch: {c.name}")
  match c,orig with
  | .recInfo r, .recInfo s =>
    if r != s then throw (IO.userError s!"Recursor mismatch: {c.name}")
  | .ctorInfo r, .ctorInfo s =>
    if r != s then throw (IO.userError s!"Constructor mismatch: {c.name}")
  | _,_ => pure ()

end Verify

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src := (← importModules #[{module := `Staircase}] {} (trustLevel := 0)).toKernelEnv
  let root := `Staircase.conjecture_6_1
  let base := (← mkEmptyEnvironment 0).toKernelEnv
  if !base.constants.toList.isEmpty then throw (IO.userError "Expected an empty kernel")
  let dst ← IO.mkRef base
  Verify.visit src dst root
  let env ← dst.get
  let some (.thmInfo _) := env.find? root | throw (IO.userError "Root theorem absent")
  let all := env.constants.toList
  for (_, c) in all do Verify.compareEntry src c
  let localDecls := all.filter fun x => (`Staircase).isPrefixOf x.1
  IO.println s!"Kernel environment rebuilt from zero with trustLevel=0"
  IO.println s!"Checked {all.length} regenerated constants, {localDecls.length} under Staircase"
  IO.println s!"PASS {root}"

import Lean
import Lean.Replay
open Lean

/-! Replay every project proof module against a fresh Std environment.
   The witness elaborator in Hints is deliberately not imported into the
   target environment. Any dependency on it would be an unknown constant. -/

def modules : List Name :=
  [`Ternary,`Geometry,`Moves,`Stripes,`Packed,`Invariant,`Stream,`Rules,
   `Checkpoints,`Small,`Eleven,`Consequences,`Combined]

def goals : List Name :=
  [`Strip.allFour,`Strip.allCompact,`Strip.periods,`Strip.bounds,`Strip.hochberg,
   `Strip.exact5,`Strip.exact7,`Strip.exact9,`Strip.exact11,`Strip.elevenCycle]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut env ← importModules #[{module := `Std}] {} (trustLevel := 0)
  let mut total := 0
  for name in modules do
    let (data,_) ← readModuleData (← findOLean name)
    let mut map : Std.HashMap Name ConstantInfo := {}
    let mut omitted := 0
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        omitted := omitted + 1
        IO.println s!"  skip generated unsafe/partial declaration {c.name}"
      else
        if let .axiomInfo _ := c then
          throw (IO.userError s!"new project axiom: {c.name}")
        map := map.insert c.name c
    let before ← IO.monoMsNow
    -- Reset only the elaborator’s per-module private-name index. The same
    -- kernel environment, including all previously checked constants, is kept.
    env ← (Environment.ofKernelEnv env.toKernelEnv).replay map
    for (n,_) in map do
      if (env.toKernelEnv.find? n).isNone then throw (IO.userError s!"missing after replay: {n}")
    total := total + map.size
    IO.println s!"{name}: checked {map.size}, unsafe/partial omitted {omitted}, {(← IO.monoMsNow)-before} ms"
    (← IO.getStdout).flush
  IO.println s!"Replay checked. {modules.length} modules, {total} declarations including generated entries."
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for name in goals do
    if (env.toKernelEnv.find? name).isNone then throw (IO.userError s!"missing: {name}")
    let (axs,_) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
      {fileName := "Replay.lean", fileMap := default} {env := env}
    for a in axs do
      if !allowed.contains a then throw (IO.userError s!"unexpected axiom {a} for {name}")
    IO.println s!"{name}: {axs}"
  IO.println "Replay and axiom audit passed."

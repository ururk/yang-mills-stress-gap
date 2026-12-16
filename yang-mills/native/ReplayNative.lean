import Lean
import Lean.Replay

/-! Replay the five new modules. The base build and the ported November
dependencies are imports of the initial environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[
    { module := `CountPressure }, { module := `DualSlices },
    { module := `YM.Spec.Closed }, { module := `YangMills.PerturbativeMatching }]
  let env ← importModules imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in #[`NativeSigned, `NativeInsert, `NativeFinal, `NativeAdmissible, `NativeMatched] do
    let file ← findOLean mod
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing module {mod}")
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Unexpected local axiom {ci.name}")
      if ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"Uncheckable local declaration {ci.name}")
      if decls.contains ci.name || (env.find? ci.name).isSome then
        throw (IO.userError s!"Duplicate declaration {ci.name}")
      decls := decls.insert ci.name ci
  for name in #[`NativeStress.representatives, `NativeStress.closed, `NativeStress.from_final,
      `NativeStress.paired_of_final, `NativeStress.admissible_rotates, `NativeStress.target,
      `NativeStress.obstruction] do
    unless decls.contains name do
      throw (IO.userError s!"Missing local declaration {name}")
  IO.println s!"Replaying {decls.size} local constants from five native extension modules"
  let checked ← env.replay decls
  for (name, _) in decls do
    if (checked.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"Missing declaration after replay {name}")
  IO.println "Native extension kernel replay passed."

import NativeFinal
import NativeMatched

/-! Check all local constants, including private helpers and generated proofs.
The two imported modules together cover the five files of the extension. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : NameSet := {}
  let mut count := 0
  for m in #[`NativeSigned, `NativeInsert, `NativeFinal, `NativeAdmissible, `NativeMatched] do
    let some idx := env.getModuleIdx? m | throwError "Missing native module {m}"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let deps ← collectAxioms ci.name
      unless deps.all (fun a => allowed.contains a) do
        throwError "Unexpected axioms for {ci.name}: {deps}"
      count := count + 1
      if let .thmInfo _ := ci then
        names := names.insert ci.name
        IO.println s!"{ci.name} depends on axioms: {deps.toList}"
  for name in #[`NativeStress.raw_of_transport, `NativeStress.representatives,
      `NativeStress.reflected, `NativeStress.rotated, `NativeStress.closed,
      `NativeStress.from_final, `NativeStress.paired_of_final,
      `NativeStress.admissible_rotates, `NativeStress.decay_of_admissible,
      `NativeStress.pressure_obstruction, `NativeStress.target_of_admissible,
      `NativeStress.rotates, `NativeStress.decay_of_matched, `NativeStress.target_of_matched,
      `NativeStress.target_of_matched_info, `NativeStress.target, `NativeStress.obstruction] do
    unless names.contains name do throwError "Missing local theorem {name}"
  IO.println s!"Axiom audit passed for {count} local constants including {names.size} theorems."

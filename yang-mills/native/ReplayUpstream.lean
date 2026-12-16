import Lean
import Lean.Replay

/-! Separate replay of the patched November dependencies over the base interface.
Every excluded compiler implementation must have its logical declaration in the
replayed set. The exclusion list must match exactly. -/
open Lean

private def lines (path : String) : IO (List String) := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (· != "")

def main (args : List String) : IO Unit := do
  let [manifest, exclusions] := args |
    throw (IO.userError "Expected original.sha256 and compiler-only.txt")
  let files ← lines manifest
  let allowed ← lines exclusions
  unless files.length == 406 && allowed.length == 43 do
    throw (IO.userError "Unexpected upstream manifest size")
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := `Mathlib }, { module := `YangMills.Existence }]
  let env ← importModules imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut repeated := 0
  let mut skipped : Array Name := #[]
  for line in files do
    let [_, path] := line.splitOn "  " | throw (IO.userError s!"Invalid pin {line}")
    let mod := ((path.replace ".lean" "").replace "/" ".").toName
    let file ← findOLean mod
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing module {mod}")
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Unexpected upstream axiom {ci.name}")
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.toString.endsWith "._unsafe_rec" && allowed.contains ci.name.toString do
          throw (IO.userError s!"Uncheckable upstream declaration {ci.name}")
        skipped := skipped.push ci.name
        continue
      -- Separate elaborations can produce the same generated theorem.
      -- Require structural equality of the proof as well as the type.
      if let some old := decls[ci.name]? <|> env.find? ci.name then
        let .thmInfo a := ci | throw (IO.userError s!"Duplicate non-theorem {ci.name}")
        let .thmInfo b := old | throw (IO.userError s!"Duplicate non-theorem {ci.name}")
        unless a.levelParams == b.levelParams && a.all == b.all &&
            Expr.equal a.type b.type && Expr.equal a.value b.value do
          throw (IO.userError s!"Different theorems named {ci.name}")
        IO.println s!"Repeated generated theorem {ci.name}"
        repeated := repeated + 1
        continue
      decls := decls.insert ci.name ci
  IO.println s!"Coalesced {repeated} structurally identical generated theorems"
  unless skipped.size == allowed.length && allowed.all (fun s => skipped.any (·.toString == s)) do
    throw (IO.userError "Compiler implementation exclusions changed")
  for name in skipped do
    unless decls.contains name.getPrefix do
      throw (IO.userError s!"Missing logical definition for {name}")
    IO.println s!"Skipping compiler implementation {name}"
  IO.println s!"Replaying {decls.size} logical constants from {files.length} upstream modules"
  let checked ← env.replay decls
  for (name, _) in decls do
    if (checked.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"Missing declaration after replay {name}")
  IO.println "Upstream kernel replay passed."

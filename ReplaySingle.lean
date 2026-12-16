import Lean
import Lean.Replay

/-!
Replay each project module in the Lean kernel against its own imports.
This keeps the scope of generated private declarations local to a module.
This check does not import Spiro into the checker itself.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := `SpiroStandalone
  let project ← importModules #[{module := mod}] {} (trustLevel := 0)
  let mut count := 0
  let mut theorems := 0
  let mut skipped := 0
  for name in project.header.moduleNames, data in project.header.moduleData do
    unless args.contains name.toString do continue
    let base ← importModules data.imports {} (trustLevel := 0)
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected nonlogical declaration {ci.name}"
        IO.println s!"  Excluded from logic replay by Lean.Replay: {ci.name}"
        skipped := skipped + 1
      else
        match ci with
        | .axiomInfo _ => throw <| IO.userError s!"Unexpected project axiom {ci.name}"
        | .thmInfo _ => theorems := theorems + 1
        | _ => pure ()
        decls := decls.insert ci.name ci
    let checked ← Environment.replay decls base
    for (n, _) in decls do
      if !checked.constants.contains n then
        throw <| IO.userError s!"Missing replayed declaration {n}"
    IO.println s!"Replayed {name} ({decls.size} declarations)"
    count := count + decls.size
  for name in args do
    unless project.header.moduleNames.contains name.toName do
      throw <| IO.userError s!"Missing module {name}"
  if args.isEmpty then throw <| IO.userError "Provide one or more module names."
  IO.println s!"Checked {count} declarations including {theorems} theorem declarations."
  IO.println s!"Lean.Replay exclusions (unsafe or partial compiler declarations): {skipped}."
  IO.println "Kernel replay passed."

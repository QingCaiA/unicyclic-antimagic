import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean --run Replay.lean`. Load the checked project, read
the project declarations, then build a second environment containing ONLY
external imports and replay the project's constants through the kernel.
Audit every theorem, including private ones, against a closed allow-list.
-/
open Lean

def projectModule (n : Name) : Bool := (`Unicyclic).isPrefixOf n

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Unicyclic}] {} 0
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut project : Array Name := #[]
  let mut codegen : NameSet := {}
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if projectModule mod then
      project := project.push mod
      for imp in data.imports do
        if !projectModule imp.module && !imports.any (·.module == imp.module) then
          imports := imports.push imp
      for ci in data.constants do
        if ci.isPartial then throw <| IO.userError s!"Partial declaration: {ci.name}"
        if ci.isUnsafe then
          -- Lean's compiler emits unsafe runtime entries for pattern matchers.
          -- The fresh logical environment does not import them. Reject every
          -- other unsafe entry and every logical reference to a runtime entry.
          let n := ci.name.toString
          unless n.endsWith "._cstage1" || n.endsWith "._cstage2" do
            throw <| IO.userError s!"Unexpected unsafe object: {ci.name}"
          codegen := codegen.insert ci.name
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Project axiom: {ci.name}"
        decls := decls.insert ci.name ci
      IO.println s!"Module {mod} ({data.constants.size} entries)"
  if project.isEmpty || decls.isEmpty then throw <| IO.userError "No project modules found"
  for (n,ci) in decls do
    for dep in ci.getUsedConstantsAsSet do
      if codegen.contains dep then throw <| IO.userError s!"{n} uses runtime object {dep}"
  IO.println s!"Nonlogical Lean codegen entries: {codegen.toList.length}. Logical references to them: 0"
  let external ← importModules imports {} 0
  if external.header.moduleNames.any projectModule then
    throw <| IO.userError "Project module in base environment"
  IO.println s!"Replaying {decls.size} declarations from {project.size} modules"
  let checked ← external.replay decls
  let mut names := #[]
  for (n,ci) in decls do
    unless (checked.find? n).isSome do
      throw <| IO.userError s!"Missing declaration after replay: {n}"
    if let .thmInfo _ := ci then
      names := names.push n
  let mut all : CollectAxioms.State := {}
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let (_, s) := ((CollectAxioms.collect n).run checked).run {}
    for a in s.axioms do
      unless allowed.contains a do throw <| IO.userError s!"{n} depends on {a}"
    IO.println s!"{n}  {s.axioms.toList}"
  for (n,_) in decls do
    all := (((CollectAxioms.collect n).run checked).run all).2
  for a in all.axioms do
    unless allowed.contains a do throw <| IO.userError s!"Unexpected transitive axiom: {a}"
  for n in [`LAT.spectrum, `LAT.diameter_threshold, `LAT.Family.attained_limits,
      `LAT.Triangle.conjecture_3_1_false, `LAT.Triangle.exact_family,
      `LAT.Triangle.example_12, `LAT.Triangle.example_13, `LAT.refute_for_each_count,
      `LAT.general_union_false, `LAT.interval_upper, `LAT.ordinary_unicyclic_iff,
      `LAT.ordinary_diameter_three_upper, `LAT.Family.all_copies] do
    unless names.contains n do throw <| IO.userError s!"Missing required theorem: {n}"
  IO.println s!"Axioms of all project declarations: {all.axioms.toList}"
  IO.println s!"PASS: {names.size} theorems, {decls.size} declarations, {project.size} modules"

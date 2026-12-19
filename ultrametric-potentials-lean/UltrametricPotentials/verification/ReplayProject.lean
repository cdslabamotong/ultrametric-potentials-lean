import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

/- Run after building the project. Arguments are the names of its modules. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  if mods.isEmpty then throw (IO.userError "Missing module names")
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut duplicates := 0
  let mut generated := 0
  let mut batches : Array (Name × Array Import × Std.HashMap Name ConstantInfo) := #[]
  for name in mods do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let (md, _) ← readModuleData (← findOLean name)
    for imp in md.imports do
      if !mods.contains imp.module && !(imports.any fun i => i.module == imp.module) then
        unless imp.module == `Init || imp.module.getRoot == `Mathlib do
          throw (IO.userError s!"Unexpected external import {imp.module}")
        imports := imports.push imp
    for ci in md.constants do
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Unproved declaration {ci.name}")
      if ci.isUnsafe || ci.isPartial then
        generated := generated + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let some old := decls[ci.name]? then
        unless old.type == ci.type && old.levelParams == ci.levelParams && old.value? == ci.value? do throw (IO.userError s!"Conflicting definitions of {ci.name}")
        duplicates := duplicates + 1
        continue
      batch := batch.insert ci.name ci
      decls := decls.insert ci.name ci
    batches := batches.push (name, md.imports, batch)
  let env ← importModules imports {} 0
  for (name, _) in decls do
    if env.constants.contains name then throw (IO.userError s!"Name already imported {name}")
  IO.println s!"Project modules {mods.length}, distinct external imports {imports.size}"
  IO.println s!"Duplicate entries {duplicates}, unsafe or partial entries excluded {generated}"
  IO.println s!"Replaying {decls.size} distinct constants"
  -- Replay in import order. Use a fresh elaborator environment around the
  -- checked kernel state at each boundary, so that module-private names
  -- from different files keep their original scopes.
  let mut result := env
  let mut done : NameSet := {}
  for _ in [:mods.length] do
    if batches.isEmpty then break
    let mut next := #[]
    for (name, deps, batch) in batches do
      if deps.any fun d => mods.contains d.module && !done.contains d.module then
        next := next.push (name, deps, batch)
      else
        let checked ← result.replay batch
        result := Environment.ofKernelEnv checked.toKernelEnv
        done := done.insert name
    if batches.size == next.size then throw (IO.userError "Unresolved project dependencies")
    batches := next
  unless batches.isEmpty do throw (IO.userError "Unprocessed modules")
  for (name, _) in decls do
    unless result.constants.contains name do throw (IO.userError s!"Missing {name}")
  IO.println "Kernel replay passed"

  -- Accumulate the transitive axiom dependencies of ALL replayed constants
  -- with the same visitor as #print axioms. Reuse the visited set.
  let mut state : Lean.CollectAxioms.State := {}
  for (name, _) in decls do
    state := (((Lean.CollectAxioms.collect name).run result).run state).2
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw (IO.userError s!"Unexpected axiom: {ax}")
  IO.println s!"Axioms across all replayed constants: {state.axioms.toList.mergeSort Name.quickLt}"

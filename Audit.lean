module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Run `lake build`, then `lake env lean Audit.lean` from the project root.
Load the private object data so even unpublished lemmas and generated helpers
are checked. Attribute declarations to their defining module, independent of
their namespace. -/
open Lean Elab Command in
run_cmd do
  let env ← importModules #[{ module := `McKinsey }, { module := `examples.Remark9 }] {} (level := .private)
  let owned := env.header.moduleNames.filter (fun name =>
    (`McKinsey).isPrefixOf name || (`examples).isPrefixOf name)
  for (dir, rootName) in #[("McKinsey", `McKinsey), ("examples", `examples)] do
    for entry in ← System.FilePath.readDir dir do
      if entry.path.extension == some "lean" then
        let source := Name.str rootName entry.path.fileStem.get!
        unless owned.contains source do
          throwError "The audited roots do not import {source}."
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if owned.contains env.header.moduleNames[index.toNat]! then
        if info.isAxiom then throwError "Project axiom: {name}"
        declarations := declarations + 1
        if info.isTheorem then theorems := theorems + 1
        for axiomName in ← withEnv env (collectAxioms name) do
          unless permitted.contains axiomName do
            throwError "{name} depends on {axiomName}."
          used := used.insert axiomName
  unless theorems > 0 do throwError "Found no project theorems."
  logInfo m!"Checked {declarations} declarations, including {theorems} theorems, in {owned.size} project modules. Axioms used: {used.toList}"

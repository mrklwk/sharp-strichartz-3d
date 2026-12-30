module

public import Solution
import all Solution
public import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[`PalomarStrichartz.sharp_three_dimensional]
  for root in roots do
    unless (env.find? root).isSome do throwError "Missing sharp theorem"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
    logInfo m!"{root} depends on {axioms}"
  -- Traverse visible proof bodies. The module system represents hidden
  -- imported bodies as axioms, so use their exported dependencies there.
  let exports := Lean.exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  let lookup := fun (e : Environment) (n : Name) =>
    match e.checked.get.find? n with
    | some (.axiomInfo _) => exports.find? e n
    | _ => none
  let (_, state) := ((roots.forM (Lean.CollectAxioms.collect lookup)).run
    (env.setExporting false)).run {}
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom in the proof dependencies: {ax}"
  logInfo m!"Independent Palomar statement, sharp estimate, and explicit Gaussian attainment: {state.seen.size} visible dependencies, standard axioms only."
  logInfo "This audit does not establish Palomar acceptance or a higher-dimensional theorem."

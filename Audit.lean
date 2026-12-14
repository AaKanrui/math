import NoncommutativeTrace.Proof
import WeightedJohnson.Proof
import EntropySeparatedBlocks.Proof
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all theorems authored by this project, including generated and
private lemmas, for axioms outside Lean's ordinary classical foundations. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if info.isTheorem && [`NoncommutativeTrace.Proof, `WeightedJohnson.Proof, `EntropySeparatedBlocks.Proof].contains modName then
        let axioms ← collectAxioms name
        let unexpected := axioms.filter (fun ax => !allowed.contains ax)
        unless unexpected.isEmpty do
          throwError "{name} uses unapproved axioms: {unexpected}"
        checked := checked + 1
  if checked == 0 then
    throwError "No project theorems were audited"
  logInfo m!"Audited {checked} project theorems; no unapproved axioms"

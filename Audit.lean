import NoncommutativeTrace.Proof
import WeightedJohnson.Proof
import EntropySeparatedBlocks.Proof
import PermanentChord.Proof
import PSDBlockLower.Proof
import PauliNorm.Proof
import TensorSymmetrization.Proof
import PositiveStability.Proof
import TreeLogConcavity.Proof
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit all theorems authored by this project, including generated and
private lemmas, for axioms outside Lean's ordinary classical foundations. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let expected : List Name := [`NoncommutativeTrace.Proof, `WeightedJohnson.Proof, `EntropySeparatedBlocks.Proof, `PermanentChord.Proof, `PSDBlockLower.Proof, `PauliNorm.Proof, `TensorSymmetrization.Proof, `PositiveStability.Proof, `TreeLogConcavity.Proof]
  let mut checked : Nat := 0
  let mut seen : List Name := []
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if info.isTheorem && expected.contains modName then
        let axioms ← collectAxioms name
        let unexpected := axioms.filter (fun ax => !allowed.contains ax)
        unless unexpected.isEmpty do
          throwError "{name} uses unapproved axioms: {unexpected}"
        checked := checked + 1
        unless seen.contains modName do
          seen := modName :: seen
  for modName in expected do
    unless seen.contains modName do
      throwError "No project theorems audited in {modName}"
  logInfo m!"Audited {checked} project theorems; no unapproved axioms"

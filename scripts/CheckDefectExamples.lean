import Lean
import DefectExamples

/- Run after `lake -d scripts/DefectExamples build` with
   `lake -d scripts/DefectExamples env lean scripts/CheckDefectExamples.lean`. -/

open Lean

run_cmd do
  let env ← getEnv
  unless env.header.moduleNames.contains `HTProof.Defect do
    throwError "The downstream project must exercise the public import for defects"
  let mut modules : Nat := 0
  let mut names : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HTProof).isPrefixOf mod || (`DefectExamples).isPrefixOf mod do continue
    modules := modules + 1
    for decl in data.constNames do
      if isPrivateName decl || decl.isInternal then continue
      names := names + 1
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} in {mod} depends on {ax}"
  logInfo m!"Checked {names} public names across {modules} project modules."

import Lean
import BulkExamples

/- Run after `lake -d scripts/BulkExamples build` with
   `lake -d scripts/BulkExamples env lean scripts/CheckBulkExamples.lean`. -/

open Lean

run_cmd do
  let env ← getEnv
  unless env.header.moduleNames.contains `HTProof.Bulk do
    throwError "The downstream project must exercise the public bulk import"
  let mut modules : Nat := 0
  let mut names : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HTProof).isPrefixOf mod || (`BulkExamples).isPrefixOf mod do continue
    modules := modules + 1
    for decl in data.constNames do
      if isPrivateName decl || decl.isInternal then continue
      names := names + 1
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} in {mod} depends on {ax}"
  logInfo m!"Checked {names} public names across {modules} project modules."

open BulkExamples HTProof.Pairing

-- Fix the intended assignment as well as nonvanishing of both classes.
example (H T : ℕ) (hd : 0 < H + T) (hle : H + T ≤ 3) :
    let M := exampleAt H T hd hle
    M.G.localClass M.F ≠ 0 ∧
    M.coupling (Parameters.truncated 3) (Parameters.coupling_mem 3) rfl ≠ 0 ∧
    Family M.G M.F :=
  coverage H T hd hle

example : exampleAt 0 1 (by decide) (by decide) = mechanics := rfl
example : exampleAt 1 0 (by decide) (by decide) = paired 1 (by decide) := rfl
example : exampleAt 0 2 (by decide) (by decide) = landau := rfl
example : exampleAt 1 1 (by decide) (by decide) = gaugedXYZ := rfl
example : exampleAt 2 0 (by decide) (by decide) = chiral := rfl
example : exampleAt 0 3 (by decide) (by decide) = chernSimons 0 3 (by decide) (by decide) := rfl
example : exampleAt 1 2 (by decide) (by decide) = chernSimons 1 2 (by decide) (by decide) := rfl
example : exampleAt 2 1 (by decide) (by decide) = bf 2 1 (by decide) := rfl
example : exampleAt 3 0 (by decide) (by decide) = quartic := rfl

import Lean
import HTProof

/- Run with `lake env lean CheckHTProof.lean` after building HTProof.
   Inspect the imported modules and the actual axiom dependencies recorded by Lean. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut owners : NameMap Name := {}
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HTProof).isPrefixOf mod do continue
    modules := modules + 1
    for dep in data.imports do
      let lower := (`HTProof.Analysis).isPrefixOf mod
      let fields := (`HTProof.Fields).isPrefixOf dep.module ||
        (`HTProof.Bulk).isPrefixOf dep.module || (`HTProof.Defect).isPrefixOf dep.module ||
        (`HTProof.Examples).isPrefixOf dep.module
      if (lower && (`HTProof.Universal).isPrefixOf dep.module) ||
          ((lower || (`HTProof.Universal).isPrefixOf mod) && fields) then
        throwError "Layer violation in {mod} importing {dep.module}"
    for decl in data.constNames do
      if isPrivateName decl || decl.isInternal then continue
      if let some prev := owners.find? decl then
        -- Lean may generate the same equation lemma in multiple clients.
        unless isReservedName env decl do
          throwError "{decl} declared in both {prev} and {mod}"
      owners := owners.insert decl mod
      count := count + 1
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} in {mod} depends on {ax}"
  logInfo m!"Checked {count} public names across {modules} HTProof modules."

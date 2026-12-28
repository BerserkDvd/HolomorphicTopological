module

public import BulkExamples.Brackets
public import BulkExamples.Corrections
public import BulkExamples.Cubic
public import BulkExamples.Holomorphic
public import BulkExamples.Potentials

/-!
# A nonzero bulk example for every 0 < H + T ≤ 3

From the root of the repository, run `lake -d scripts/BulkExamples build`.

* `offShell` gives the homological and Ward identities for arbitrary couplings.
* `solve` starts with a single zero at the signed loop parameter.
* `Solution.operations` gives the differential, bracket and triple homotopy.
  `Solution.pair_iff` tests their binary bracket by simultaneous perturbations.
* `Model.solve` starts with a consistent density and any even coefficient in
  the nilpotent ideal. For example, `chiral.solve P hr he` supplies the
  heat limits, the interaction differential and the first-jet test.
* `cubic_test`, `xyz_test` and `holomorphic_truncated` characterize whole families.

H counts complex directions and T counts real topological directions.
The bulk propagator requires H + T > 0.
-/

@[expose] public section
noncomputable section
namespace BulkExamples
open HTProof.Pairing

/-- Every admissible pair has an explicit case. No default theory is chosen. -/
def exampleAt (H T : ℕ) (hd : 0 < H + T) (hle : H + T ≤ 3) : Model H T :=
  match H, T with
  | 0, 1 => mechanics
  | 1, 0 => paired 1 (by decide)
  | 0, 2 => landau
  | 1, 1 => gaugedXYZ
  | 2, 0 => chiral
  | 0, 3 => chernSimons 0 3 (by decide) (by decide)
  | 1, 2 => chernSimons 1 2 (by decide) (by decide)
  | 2, 1 => bf 2 1 (by decide)
  | 3, 0 => quartic
  | 0, 0 | 0, _+4 | 1, _+3 | 2, _+2 | 3, _+1 | _+4, _ => by omega

/-- At each pair, the interaction class and a formal coupling are nonzero,
and the analytic and algebraic conclusions hold for the entire family. -/
theorem coverage (H T : ℕ) (hd : 0 < H + T) (hle : H + T ≤ 3) :
    let M := exampleAt H T hd hle
    M.G.localClass M.F ≠ 0 ∧
    M.coupling (Parameters.truncated 3) (Parameters.coupling_mem 3) rfl ≠ 0 ∧
    Family M.G M.F :=
  let M := exampleAt H T hd hle
  ⟨M.nonzero, M.coupling_ne, family_iff.mpr M.consistent⟩

/-- Each example gives the heat limits and the same differential on arbitrary interactions through
the public API, over every parameter algebra and for every even coefficient in the ideal. -/
theorem heatAndOperations (H T : ℕ) (hd : 0 < H + T) (hle : H + T ≤ 3) {R : Type} [Ring R]
    [Algebra ℂ R] (P : Parameters R) {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    let M := exampleAt H T hd hle
    let g := M.coupling P hr he
    Heat M.G P g ∧ (M.solve P hr he).operations.differential =
      M.G.differential M.consistent.pos M.consistent.compatible (P := signed H T P) g :=
  ⟨((exampleAt H T hd hle).solve P hr he).heat, ((exampleAt H T hd hle).solve P hr he).unary⟩

end BulkExamples

module

public import HTProof.Bulk
public import HTProof.Defect.Background
public import HTProof.Defect.Operations
public import HTProof.Defect.Point
public import HTProof.Examples.DefectBasic
public import HTProof.Examples.DefectPoint
public import HTProof.Fields.ConvertedLoops
public import HTProof.Fields.DefectFeynmanSums

/-!
# HT theories with one defect

Import `HTProof.Defect`. The bulk is `X = ℂ^(h+r) × ℝ^(t+s)` and the defect `Y = ℂ^h × ℝ^t`, with
`r+s > 0`. The free theory `G` has its fields on all of `X`. There are three cases.

1. **A defect of positive dimension**, `h+t > 0`, with fields of its own or without
   (`Defect/Theory.lean`). The free theory on the defect is `A`. For a coupling `g` in the bulk over
   `P` and a coupling `δ` on the defect use `S := Defect.solve G A hd hc hG P g δ h₁ h₂`, where `h₁`
   is the equation `η(g) = 0` of the bulk and `h₂ : Defect.defectEta G A hd hc P g δ = 0`.
2. **Any defect without fields of its own**, also a point (`Defect/Point.lean`), with
   `Defect.Point.Solution`.
3. **An interface** `ℂ^h × ℝ^t` in `ℂ^h × ℝ^(t+1)`, `h+t > 0`, between two couplings `g₀` and `g₁`
   of the same bulk fields (`Defect/Interface.lean`), with `Defect.Interface.Solution`.

In each case

* `offShell` gives the limits without counterterms and the Ward identity for arbitrary couplings.
* `S.theory hA` is the existence theorem, and `S.master hA L hL` tests all fields at the scale
  `L > 0`. Here `hA` says that the propagator on the defect is graded symmetric. In the second case
  there is no `hA`. Conversely `solution_iff` recovers a solution from any one positive scale, and
  `solution_iff_theory` from the existence of the theory.

In the first and the third case (`Defect/Operations.lean`)

* `S.operations hA` provides the differential, the bracket and the triple homotopy on the
  interactions of the defect. `S.pair_iff hA` tests the bracket with two perturbations, and
  `S.change hA f` is the solution after a change `f` of the parameter algebra.

In the first and the second case `S.bulkSolution` is the solution of `HTProof.Bulk` for the bulk
alone. Nothing about the bulk has to be proved again for a defect. For an interface `S.below` and
`S.above` are the equations for the two couplings of the bulk.

**Couplings which depend on the position** (`Defect/Background.lean`). Let the anomaly on a defect
of the first case be a combination of restrictions of suitable operators of the bulk. Then it is
cancelled by terms of the bulk whose coefficients depend on the position in the directions normal to
the defect: a jump, a pole or the field of a monopole, in general the propagator from the defect. If
the bulk is linear in the momenta, use `Defect.Background.solve`. The result is a `Defect.Solution`
for a bulk with more fields. An interface as in the third case is an example.

**Directions.** The defect takes its directions from the bulk. To let it have a holomorphic
direction which consists of two topological directions of the bulk, first replace the bulk by a
theory in which these two are one holomorphic direction (`PairingData.converted` in
`Fields/ConvertedDirections.lean`, `PairingData.Consistent.converted` in
`Fields/ConvertedLoops.lean`). That this is the old theory in another gauge is not a theorem here.

**From densities.** Theories are often given by a density `F` in the bulk and a density `E` on the
defect. If they define a theory over all parameter algebras (`Pairing.Defect.Intrinsic.Consistent`,
or `Pairing.Defect.Oriented.Consistent` without fields on the defect), `Defect.fromDensity` and
`Defect.Point.fromDensity` specialize them to any even coefficients in the ideal. The criteria for
such densities are in `Examples/DefectBasic.lean` and, for a defect without fields of its own, in
`Examples/DefectPoint.lean`. Both come with this import.
-/

@[expose] public section
noncomputable section
namespace HTProof.Defect

open HTProof.Pairing Operator
open HTProof.Pairing.Defect (dim_pos labels)
open HTProof.Pairing.Defect.Intrinsic

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- **Two densities `F` and `E` which define a theory with a defect** give a solution over every
parameter algebra, for every even coefficient `x` in its ideal. -/
theorem fromDensity {ι κ : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
    {A : PairingData κ h t} {F : Alg G.odd (h+r)} {E : Alg (defectTheory G A).odd h}
    (he : Pairing.Defect.Intrinsic.Consistent G A F E) (hd : 0 < h+t) (hc : 0 < r+s)
    (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) (hE : Homogeneous (defectTheory G A).odd (h+t) E)
    (P : Parameters R) {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    Solution G A hd hc hG P (G.coupling P hF hx hx')
      (.ofSmall ((defectTheory G A).coupling P hE hx hx')) := by
  obtain ⟨_, _, _, _, _, _, h1⟩ := he
  have h2 := (isTheory_iff hG hA hd hc).mp (h1 R P x hx hx')
  exact ⟨h2.1, (FiniteCoupling.eta_ofSmall hA hd hc _ _).trans h2.2⟩

/-- **Two densities `F` and `E` which define a theory with a defect without fields of its own**, for
example at a point, give a solution over every parameter algebra, for all even coefficients `x` and
`y` in its ideal. -/
theorem Point.fromDensity {ι : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
    {F : Alg G.odd (h+r)} {E : Alg (labels G.odd h t r).odd h}
    (he : Pairing.Defect.Oriented.Consistent G F E) (hc : 0 < r+s) (hG : G.fields.Compatible)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) (hE : Homogeneous (labels G.odd h t r).odd (h+t) E)
    (P : Parameters R) {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal)
    (hy' : P.parity y = y) : Point.Solution G hc hG P (G.coupling P hF hx hx')
      ((labels G.odd h t r).coupling P hE hy hy') := by
  obtain ⟨_, _, _, _, h1⟩ := he
  have h2 := (Pairing.Defect.Oriented.isTheory_iff hG hc).mp (h1 R P x y hx hx' hy hy')
  exact ⟨h2.1, h2.2⟩

end HTProof.Defect
end

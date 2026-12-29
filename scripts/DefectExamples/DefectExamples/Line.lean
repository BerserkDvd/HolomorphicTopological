module

public import HTProof.Defect
public import HTProof.Examples.ChernSimonsDefect

/-!
# A line in Chern–Simons theory on `ℝ³`

Chern–Simons theory of a semisimple Lie algebra `L` with a nonzero multiple `k` of the Killing form,
and on a line in `ℝ³` fields in any finite-dimensional representation `M` with their momenta, which
are coupled to the gauge field by `∑ b_i ⁅c, Y⁆^i`. The theorems of `HTProof.Defect` apply to it: the
couplings are a solution (`line`), and the interactions on the line have a differential, which squares
to zero, and a bracket.
-/

@[expose] public section
noncomputable section
namespace DefectExamples

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator

variable {α δ L M : Type} [Fintype α] [Fintype δ] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M]
  [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] [Module.Finite ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] (b : Module.Basis α ℂ L) (m : Module.Basis δ ℂ M) {o : δ → Bool}
  (hm : ∀ (x : L) i j, m.repr ⁅x, m j⁆ i ≠ 0 → o i = o j) {k : ℂ} (hk : k ≠ 0)

/-- The free fields of Chern–Simons theory on `ℝ³`, with the form `k` times the Killing form. -/
abbrev chernSimonsFields : PairingData α (0+0) (1+2) :=
  ChernSimons.free (H := 0) (T := 3) (by decide) (ChernSimons.killing_nondegenerate hk) b

include hm in
/-- **The line is a solution** over every parameter algebra, for every even `x` in its ideal. The
differential on the interactions of the line squares to zero. -/
theorem line {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) : ∃ (hG : (chernSimonsFields b hk).fields.Compatible)
      (hA : (cotangent 0 1 o).fields.Compatible)
      (hF : Homogeneous (chernSimonsFields b hk).odd (0+0+(1+2))
        (ChernSimons.density 0 (k • killingForm ℂ L) b))
      (hE : Homogeneous (Defect.defectTheory (h := 0) (t := 1) (r := 0) (s := 2)
        (chernSimonsFields b hk) (cotangent 0 1 o)).odd (0+1) (ChernSimonsDefect.wilsonLine b m))
      (S : Defect.Solution (h := 0) (t := 1) (r := 0) (s := 2) (chernSimonsFields b hk)
        (cotangent 0 1 o) one_pos two_pos hG P (PairingData.coupling _ P hF hx hx')
          (.ofSmall (PairingData.coupling _ P hE hx hx'))),
      ∀ X, (S.operations hA).differential ((S.operations hA).differential X) = 0 := by
  have he := chernSimons_wilsonLine_semisimple b m hm hk
  obtain ⟨_, _, hG, hA, hF, hE, -⟩ := id he
  exact ⟨hG, hA, hF, hE, Defect.fromDensity he _ _ hG hA hF hE P hx hx',
    HomologicalField.differential_square _⟩

end DefectExamples

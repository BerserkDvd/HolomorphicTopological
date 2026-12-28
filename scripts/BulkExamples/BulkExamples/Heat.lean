module

public import HTProof.Bulk

/-!
# A client with a single public import

One signed zero gives the heat limits and the algebra. Changing coefficients
preserves the master equation and the differential on interactions.
-/

@[expose] public section
noncomputable section
namespace BulkExamples

open HTProof HTProof.Pairing Operator
open scoped TensorProduct

-- The other files of the project use these names without the prefix `HTProof.Bulk`.
export HTProof.Bulk (signed Master OffShell offShell Heat master_iff_linear
  firstOrder bothParities Solution solve solution_iff)

namespace Solution
export HTProof.Bulk.Solution (zero identities heat master square scalars tangent jets insertion
  operations unary derivation jacobi pair_iff)
end Solution

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible)
  (P : Parameters R) (g : G.SpaceAt P (H+T))

/-- The heat action and the Taylor field use the same coupling and the same Ward identity. -/
theorem atSolution (hg : G.eta hd hG (Bulk.signed H T P) g = 0) :
    let s := Bulk.solve G hd hG P g hg
    Bulk.Heat G P g ∧
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd H T σ J) (L : ℝ), 0 < L →
      G.wickDefect φ P g hG hd L = -(OddExtension.coeff P.parity).lTensor _
        (G.wickAction φ P.extend (G.shiftCoupling P g (G.eta hd hG (Bulk.signed H T P) g))
          hG hd L)) ∧
    s.operations.differential = G.differential hd hG (P := Bulk.signed H T P) g ∧
    s.operations.differential ^ 2 = 0 := by
  let s := Bulk.solve G hd hG P g hg
  exact ⟨s.heat, s.identities.ward, s.unary, s.unary.symm ▸ s.square⟩

/-- A test at one scale suffices, even for conclusions over a new algebra. -/
theorem changeAtScale {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (f : Quantum.Change P Q) (L : ℝ) (hL : 0 < L) (test : Master G hd hG P g L)
    (X : In G.odd H ⊗[ℂ] R) :
    let g' := Quantum.transport G f g
    Heat G Q g' ∧
    G.differential hd hG (P := signed H T Q) g' (f.alg.toLinearMap.lTensor _ X) =
      f.alg.toLinearMap.lTensor _ (G.differential hd hG (P := signed H T P) g X) := by
  have s := (Bulk.solution_iff G hd hG P g L hL).mpr test
  exact ⟨(s.change f).heat, s.differential_change f X⟩

end BulkExamples

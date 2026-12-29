module

public import HTProof.Universal.IntrinsicClockAction

/-!
# When the integral of the contracted graph is not zero

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The defect is smaller than the
bulk. The integral of a graph with defect edges over the positions and the times is zero, unless its
defect edges are all edges between vertices on the defect and `τ ≥ 0` for every induced graph with
an edge (`Supported`, `graphValue_support`). The same holds for the contracted graph and the linear
functional `contracted` on the polynomials in the gradients and the shifts: if one of its values is
not zero, the contracted graph has these two properties (`contracted_support`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory BoxTrace MvPolynomial
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n)) (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (L : ℝ)

/-- The defect edges `E` are all edges between vertices on the defect, and `τ ≥ 0` for every induced
graph with an edge. -/
def Supported (h t r s : ℕ) := E = G.edgeSet D ∧ Sparse D G E h t r s

/-- The integral of a graph is zero if at every point with positive times the factor of the
derivatives in the shifts or the product of the propagators is zero. -/
theorem graphValue_zero
    (hz : ∀ z : Points D h t r s m, (∀ i, 0 < z.2 i) →
      G.lift.zFactor u (ambient D z) = 0 ∨ product D G E h t r s 0 (ambient D z) = 0) :
    graphValue D G E u a L = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro τ hτ
  apply integral_eq_zero_of_ae
  refine .of_forall fun x => ?_
  rcases hz (x,τ) (fun i => (hτ i (Set.mem_univ _)).1) with h|h <;>
    simp [positionKernel,ambient] at h ⊢ <;> simp [h]

/-- If the integral of a graph is not zero, the graph has the property `Supported`. -/
theorem graphValue_support (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
    (hn : graphValue D G E u a L ≠ 0) : Supported D G E h t r s := by
  by_contra hh
  apply hn
  refine graphValue_zero D G E u a L fun z hp => Or.inr ?_
  by_contra hz
  exact hh ⟨selection D G (on_ambient D z) hp hc 0 had hz,
    sparse D G E hp 0 (on_ambient D z) hz⟩

/-- If the functional `contracted` is not zero, the contracted graph has the property
`Supported`. -/
theorem contracted_support (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
    (hn : contracted D G E C u a L ≠ 0) :
    Supported (outerMarks D C) (G.contract C) (outerSpecies G E C) h t r s := by
  by_contra hh
  apply hn
  apply (basisMonomials _ ℂ).ext
  intro p
  rw [contracted,Module.Basis.constr_basis,LinearMap.zero_apply]
  by_contra hz
  exact hh (graphValue_support _ _ _ _ _ _ (outer_allowed had) hc hz)

end HTProof.Graph.Defect.Intrinsic
end

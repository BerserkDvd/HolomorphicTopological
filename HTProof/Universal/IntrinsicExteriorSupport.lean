module

public import HTProof.Universal.IntrinsicClockAction

/-!
# Support of the exterior Wick amplitude

Section 7, U8(d) and D3. Even after taking the exterior clock
integrals, nonzero contributions require precisely the intrinsic
propagators between confined vertices, and sparsity of every subset.
This holds for the entire linear functional on insertion polynomials.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory BoxTrace MvPolynomial
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n)) (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (L : ℝ)

def Supported (h t r s : ℕ) := E = G.edgeSet D ∧ Sparse D G E h t r s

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

theorem graphValue_support (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
    (hn : graphValue D G E u a L ≠ 0) : Supported D G E h t r s := by
  by_contra hh
  apply hn
  refine graphValue_zero D G E u a L fun z hp => Or.inr ?_
  by_contra hz
  exact hh ⟨selection D G (on_ambient D z) hp hc 0 had hz,
    sparse D G E hp 0 (on_ambient D z) hz⟩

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

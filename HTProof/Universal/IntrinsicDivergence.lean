module

public import HTProof.Universal.DefectDivergence
public import HTProof.Universal.IntrinsicProject

/-!
# Divergence on the mixed fibre with intrinsic fields

Layer U, for section 7 of `SPEC.md`, U1 and U8(c). The propagators of the edges `E` of a graph
depend only on the directions along the defect. The form `source` of such a graph has Gaussian
bounds in all directions, and it is closed on the configurations with the vertices `D` on the
defect. So the theorem on the divergence of `DefectDivergence.lean` applies (`integrated`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory GraphDir
open scoped Classical

variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The component `j` of the current of the graph with the edges `E` on the defect. -/
def field (j : J n m h t r s) (z : Points D h t r s m) :=
  current D m h t r s j (source G E u a (ambient D z))

/-- The flux of the graph integral in the direction of the time of the edge `e`. -/
def flow (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (e : Fin m) (τ : Times m) :=
  ∫ z, field D G E u a (GraphDir.time e) (z,τ)

variable {a G} (hg : G.Connected) (ha : IsTestData a) {τ : Times m} (hp : τ ∈ posTimes m)
include hg ha hp

/-- The components of the current are dominated by integrable functions of the positions, with their
derivatives in the times. -/
theorem dominated (j : J n m h t r s) :
    FibreDominated volume (field D G E u a j) τ :=
  formField_dominated (l := top D m h t r s) D (gauss G E u a hg ha) hp j

/-- The fluxes are differentiable at positive times. -/
theorem diff_flow (e : Fin m) : DifferentiableAt ℝ (flow D G E u a e) τ :=
  (dominated D E u hg ha hp (GraphDir.time e)).hasFDerivAt_integral.differentiableAt

/-- **Stokes' theorem for the integral over the positions** of a graph with vertices and edges on
the defect. -/
theorem integrated (had : E ⊆ G.edgeSet D) :
    (∑ e, fderiv ℝ (flow D G E u a e) τ (Pi.single e 1)) =
      ∫ z, top D m h t r s (source G E u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) :=
  (formField_integrated D (gauss G E u a hg ha) (fun _ hj => top_normal D hj) hp).trans
    (integral_congr_ae (.of_forall fun z =>
      congrArg _ (d_source D G E u had (on_ambient D (z,τ)) hp ha)))

end HTProof.Graph.Defect.Intrinsic
end

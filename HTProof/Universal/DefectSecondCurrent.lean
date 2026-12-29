module

public import HTProof.Universal.DefectStokes

/-!
# Mixed current with a second marked clock

Layer U, for section 7 of `SPEC.md`, U7. The theorem on the divergence of `DefectDivergence.lean`
for the functional with one more factor `dt_ω`: differentiating the second current gives the first
current of the differential of the test form (`integrated`). Both time insertions precede the test
form.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Second
open Grassmann MeasureTheory GraphDir
open scoped Classical

variable {n m h t r s k : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The component `j` of the second current: the top coefficient of `dt_ω θ_j x`, as a linear
function of the form `x`. -/
def current (ω : Fin m) (D : Finset (Fin n)) (h t r s : ℕ) (j : J n m h t r s) :=
  Graph.Defect.current D m h t r s (time ω) ∘ₗ LinearMap.mulLeft ℂ (θ j)

/-- The component `j` of the second current of the form of a graph. -/
def field (j : J n m h t r s) (z : Points D h t r s m) :=
  current ω D h t r s j (source G u a (ambient D z))

/-- The flux of the marked graph integral in the direction of the time of the edge `e`. -/
def flow (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (e : Fin m) (τ : Times m) :=
  ∫ z, field ω D G u a (time e) (z,τ)

/-- The first current annihilates the normal directions of the vertices on the defect. -/
theorem current_normal {j : J n m h t r s} (hj : ¬ Kept D j) (x : Grassmann (J n m h t r s)) :
    Graph.Defect.current D m h t r s (time ω) (θ j * x) = 0 := by
  rw [Graph.Defect.current,LinearMap.comp_apply,LinearMap.mulLeft_apply,← mul_assoc,θ_mul_θ_comm,
    neg_mul,mul_assoc,map_neg,top_normal D hj,neg_zero]

section

variable {a G} (hg : G.Connected) (ha : IsTestData a) {τ : Times m} (hp : τ ∈ posTimes m)
include hg ha hp

/-- The components of the second current are dominated by integrable functions of the positions,
with their derivatives in the times. -/
theorem dominated (j : J n m h t r s) :
    FibreDominated volume (field ω D G u a j) τ :=
  formField_dominated (l := Graph.Defect.current D m h t r s (time ω)) D (gauss G u a hg ha) hp j

/-- The fluxes are differentiable at positive times. -/
theorem diff_flow (e : Fin m) : DifferentiableAt ℝ (flow ω D G u a e) τ :=
  (dominated ω D u hg ha hp (time e)).hasFDerivAt_integral.differentiableAt

/-- **Stokes' theorem for the integral over the positions**, with the marked edge `ω`. -/
theorem integrated :
    (∑ e, fderiv ℝ (flow ω D G u a e) τ (Pi.single e 1)) =
      ∫ z, Graph.Defect.current D m h t r s (time ω)
        (source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) :=
  (formField_integrated D (gauss G u a hg ha) (fun _ hj => current_normal ω D hj) hp).trans
    (integral_congr_ae (.of_forall fun z => congrArg _ (source_d D u ha hp z)))

end

/-- There is no flux in the direction of the marked time. -/
theorem flow_self (a : TestForm n (h+r) (t+s)) (G : Graph n m) (τ : Times m) :
    flow ω D G u a ω τ = 0 := by
  simp [flow,field,current,Graph.Defect.current,← mul_assoc,θ_mul_self]

/-- The flux changes its sign if the two edges are exchanged. -/
theorem flow_swap (a : TestForm n (h+r) (t+s)) (G : Graph n m) (e : Fin m) (τ : Times m) :
    flow ω D G u a e τ = -flow e D G u a ω τ := by
  rw [flow,flow,← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [field,current,Graph.Defect.current,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    ← mul_assoc]
  rw [θ_mul_θ_comm,neg_mul,map_neg]

end HTProof.Graph.Defect.Second
end

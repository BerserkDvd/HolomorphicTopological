module

public import HTProof.Universal.DefectFrame
public import HTProof.Universal.DefectMixed
public import HTProof.Universal.DefectTestSplit
public import HTProof.Universal.SingleVertex

/-!
# The differential as a divergence on the mixed fibre

Layer U, for section 7 of `SPEC.md`, U1 and U8(c). Let `S` be a form in the positions and times of a
graph all of whose coefficients have Gaussian bounds, and let `l` be a linear functional which
annihilates the normal directions of the vertices on the defect. On the configurations with these
vertices on the defect the function `l (d S)` is the divergence of the functions `l (θ_j S)`: for a
direction along these configurations this is the chain rule, and in the other directions both sides
vanish (`formField_divergence`). So at fixed times the integral of `l (d S)` over the positions is
the divergence, in the times, of the fluxes (`formField_integrated`).

For the form of a graph with the test form `a` (`source`) and the top coefficient (`top`) this gives
the integral for the differential of `a` (`integrated`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir
open scoped Classical

variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The form of a graph in the positions and times: the test form `a` times the propagators of the
edges and the factors `u` of their holomorphic derivatives. -/
def source (p : X n m h t r s) : Grassmann (J n m h t r s) :=
  G.lift.zFactor u p • (posEmbed (a p.1) * G.lift.anchoredForm 0 0 p)

/-- The top coefficient of the restriction of a form to the configurations with the vertices `D` on
the defect, with the normalization of the volume of the positions. -/
def top (m h t r s : ℕ) : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ :=
  normalization D h r • (coeff Finset.univ ∘ₗ
    (ExteriorAlgebra.map (proj D m h t r s)).toLinearMap)

/-- The component `j` of the current: the top coefficient of `θ_j x`, as a linear function of the
form `x`. -/
def current (m h t r s : ℕ) (j : J n m h t r s) :=
  top D m h t r s ∘ₗ LinearMap.mulLeft ℂ (θ j)

/-- The component `j` of the current of the form of a graph. -/
def field (j : J n m h t r s) (z : Points D h t r s m) :=
  current D m h t r s j (source G u a (ambient D z))

/-- The restriction of the form of a graph to the configurations with the vertices `D` on the
defect: the test form times the restricted propagators. -/
theorem projected (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i) :
    ExteriorAlgebra.map (proj D m h t r s) (source G u a p) =
      G.lift.zFactor u p • (pullForm D m h t r s (a p.1) * product D G h t r s 0 p) := by
  rw [source,map_smul,← G.testForm_eq_lift,Graph.testForm]
  simp only [Pi.mul_apply,map_mul,pullForm,AlgHom.comp_apply,product,List.ofFn_eq_map,
    Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun e _ => (edge D G e _ (hp e)).symm)

/-- All coefficients of the form of a connected graph have Gaussian bounds. -/
theorem gauss (hg : G.Connected) (ha : IsTestData a)
    (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ) :
    Gauss1 (posTimes m) (fun p => l (source G u a p)) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  simp only [source,map_smul,smul_eq_mul]
  exact G.lift.gauss1_test (pin v) (hg.lift_append_pin v) (fun _ => one_pos) hv l u

section General

variable (S : X n m h t r s → Grassmann (J n m h t r s)) (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ)

/-- The function `l (θ_j S)` on the configurations with the vertices `D` on the defect. -/
def formField (j : J n m h t r s) (z : Points D h t r s m) : ℂ := l (θ j * S (ambient D z))

variable {S l} (hS : ∀ l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ, Gauss1 (posTimes m) fun p => l (S p))
  (hl : ∀ j, ¬ Kept D j → ∀ x, l (θ j * x) = 0) {τ : Times m} (hp : τ ∈ posTimes m)

include hS hp in
/-- The function and its derivatives are dominated by integrable functions of the positions. -/
theorem formField_dominated (j : J n m h t r s) : FibreDominated volume (formField D S l j) τ :=
  ((hS (l ∘ₗ LinearMap.mulLeft ℂ (θ j))).restrict_fibre (merge D h t r s)
    (merge_norm D)).fibreDominated (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s)))
      isOpen_posTimes hp

include hS hl hp

/-- The derivative in a direction along the configurations is a derivative of the form. -/
theorem formField_deriv (j : J n m h t r s) (z : JointSpace n Dᶜ.card h t r s) :
    (lifted D m h t r s).deriv j (formField D S l j) (z,τ) =
      l (θ j * Form.mapCoeff ((graphFrame n m (h+r) (t+s)).deriv j) S (ambient D (z,τ))) := by
  by_cases hk : Kept D j
  · let A := inclusion D h t r s m
    let L := l ∘ₗ LinearMap.mulLeft ℂ (θ j)
    let f := fun p => L (S p)
    have hd : Form.DiffAt S (ambient D (z,τ)) := fun K => (hS (coeff K)).1 _ _ hp
    have hd' : DifferentiableAt ℝ f (A (z,τ)) := (hS L).1 _ _ hp
    change _ = L _
    rw [← Form.deriv_linear_apply _ _ _ hd]
    change (lifted D m h t r s).deriv j (f ∘ A) (z,τ) =
      (graphFrame n m (h+r) (t+s)).deriv j f (A (z,τ))
    obtain ⟨hr,hi⟩ := tangent_vectors D j hk
    simp only [Frame.deriv,fderiv_comp (f := A) (z,τ) hd' A.differentiableAt,
      A.fderiv,ContinuousLinearMap.comp_apply,lifted,A,inclusion_resolve D hr,
      inclusion_resolve D hi]
  · rw [show formField D S l j = fun _ => 0 from funext fun _ => hl j hk _,Frame.deriv_const,
      hl j hk]

/-- **The differential as a divergence** on the configurations with the vertices `D` on the
defect. -/
theorem formField_divergence (z : JointSpace n Dᶜ.card h t r s) :
    (∑ j, (lifted D m h t r s).deriv j (formField D S l j) (z,τ)) =
      l (Form.d (graphFrame n m (h+r) (t+s)) S (ambient D (z,τ))) := by
  rw [Form.d,Form.dOn,map_sum]
  exact Finset.sum_congr rfl fun j _ => formField_deriv D hS hl hp j z

omit hS hl hp in
/-- The directions of the positions do not change the times. -/
theorem position_time_zero (i : PosDir n (h+r) (t+s)) :
    ((lifted D m h t r s).re (Sum.inlₗ i)).2 = 0 ∧
    ((lifted D m h t r s).im (Sum.inlₗ i)).2 = 0 := ⟨rfl,rfl⟩

omit hS hl hp in
/-- The directions of the times. -/
theorem lifted_time (e : Fin m) :
    (lifted D m h t r s).re (time e) = (0,Pi.single e 1) ∧
    (lifted D m h t r s).im (time e) = 0 := by
  simp [lifted,resolve,tangentPoint,normalPoint,normalPos,graphFrame,time,Function.comp_def]
  exact ⟨rfl,rfl⟩

/-- **The integral of the differential over the positions** is the divergence, in the times, of the
integrals of the functions `l (dt_e S)`. -/
theorem formField_integrated :
    (∑ e, fderiv ℝ (fun x => ∫ z, formField D S l (time e) (z,x)) τ (Pi.single e 1)) =
      ∫ z, l (Form.d (graphFrame n m (h+r) (t+s)) S (ambient D (z,τ))) := by
  let F := lifted D m h t r s
  have hd (j : J n m h t r s) := formField_dominated (l := l) D hS hp j
  simp_rw [← formField_divergence D hS hl hp]
  rw [integral_finsetSum _ (fun j _ => (hd j).integrable_frameDeriv F j),sum_graphDir]
  have hz (i : PosDir n (h+r) (t+s)) := (hd (Sum.inlₗ i)).integral_frameDeriv_fibre F (Sum.inlₗ i)
    (position_time_zero D i).1 (position_time_zero D i).2
  rw [Finset.sum_eq_zero (fun i _ => hz i),zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [(hd (time e)).fderiv_integral_apply (Pi.single e 1)]
  have hr : F.re (Sum.inrₗ e) = (0,Pi.single e 1) := (lifted_time D e).1
  have him : F.im (Sum.inrₗ e) = 0 := (lifted_time D e).2
  simp only [Frame.deriv,hr,him,map_zero,mul_zero,add_zero]
  rfl

end General

/-- The top coefficient annihilates the normal directions of the vertices on the defect. -/
theorem top_normal {j : J n m h t r s} (hj : ¬ Kept D j) (x : Grassmann (J n m h t r s)) :
    top D m h t r s (θ j * x) = 0 := by
  have he : proj D m h t r s (Pi.single j 1) = 0 := by
    funext i
    exact Pi.single_eq_of_ne (show i.val ≠ j from fun he => hj (he ▸ i.prop)) _
  simp [top,θ,ExteriorAlgebra.map_apply_ι,he]

/-- The flux of the graph integral in the direction of the time of the edge `e`. -/
def flow (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (e : Fin m) (τ : Times m) :=
  ∫ z, field D G u a (time e) (z,τ)

variable {a G} (hg : G.Connected) (ha : IsTestData a) {τ : Times m} (hp : τ ∈ posTimes m)

include ha hp in
/-- The differential of the form of a graph is the form for the differential of the test form. -/
theorem source_d (z : JointSpace n Dᶜ.card h t r s) :
    Form.d (graphFrame n m (h+r) (t+s)) (source G u a) (ambient D (z,τ)) =
      source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ)) :=
  G.lift.d_test u (p := ambient D (z,τ)) (a := a)
    (fun I => ((ha.1 I).differentiable (by simp)).differentiableAt) hp

include hg ha hp

/-- The components of the current are dominated by integrable functions of the positions, with their
derivatives in the times. -/
theorem dominated (j : J n m h t r s) :
    FibreDominated volume (field D G u a j) τ :=
  formField_dominated (l := top D m h t r s) D (gauss G u a hg ha) hp j

/-- The fluxes are differentiable at positive times. -/
theorem diff_flow (e : Fin m) : DifferentiableAt ℝ (flow D G u a e) τ :=
  (dominated D u hg ha hp (time e)).hasFDerivAt_integral.differentiableAt

/-- **Stokes' theorem for the integral over the positions** of a graph with vertices on the
defect. -/
theorem integrated :
    (∑ e, fderiv ℝ (flow D G u a e) τ (Pi.single e 1)) =
      ∫ z, top D m h t r s (source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) :=
  (formField_integrated D (gauss G u a hg ha) (fun _ hj => top_normal D hj) hp).trans
    (integral_congr_ae (.of_forall fun z => congrArg _ (source_d D u ha hp z)))

end HTProof.Graph.Defect
end

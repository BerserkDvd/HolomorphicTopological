module

public import HTProof.Universal.DefectFrame
public import HTProof.Universal.DefectFlux

/-!
# The differential as a divergence on the mixed fibre

Section 7, U1 and U8(c). Apply a constant functional to the ambient
form with one differential inserted. A forbidden insertion vanishes.
For a retained insertion, the chain rule gives the lifted derivative.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann MeasureTheory GraphDir
open scoped Classical

variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

def source (p : X n m h t r s) : Grassmann (J n m h t r s) :=
  G.lift.zFactor u p • (posEmbed (a p.1) * G.lift.anchoredForm 0 0 p)

def top (m h t r s : ℕ) : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ :=
  normalization D h r • (coeff Finset.univ ∘ₗ
    (ExteriorAlgebra.map (proj D m h t r s)).toLinearMap)

def current (m h t r s : ℕ) (j : J n m h t r s) :=
  top D m h t r s ∘ₗ LinearMap.mulLeft ℂ (θ j)

def field (j : J n m h t r s) (z : Points D h t r s m) :=
  current D m h t r s j (source G u a (ambient D z))

theorem projected (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i) :
    ExteriorAlgebra.map (proj D m h t r s) (source G u a p) =
      G.lift.zFactor u p • (pullForm D m h t r s (a p.1) * product D G h t r s 0 p) := by
  rw [source,map_smul,← G.testForm_eq_lift,Graph.testForm]
  simp only [Pi.mul_apply,map_mul,pullForm,AlgHom.comp_apply,product,List.ofFn_eq_map,
    Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun e _ => (edge D G e _ (hp e)).symm)

theorem gauss (hg : G.Connected) (ha : IsTestData a)
    (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ) :
    Gauss1 (posTimes m) (fun p => l (source G u a p)) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  simp only [source,map_smul,smul_eq_mul]
  exact G.lift.gauss1_test (pin v) (hg.lift_append_pin v) (fun _ => one_pos) hv l u

variable {a G} (hg : G.Connected) (ha : IsTestData a) {τ : Times m} (hp : τ ∈ posTimes m)

local instance jointBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

local instance jointHaar {p : ℕ} : (volume : Measure (JointSpace n p h t r s)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Positions n h t))
    (volume : Measure (Positions p r s))

include hg ha hp

theorem dominated (j : J n m h t r s) :
    FibreDominated volume (field D G u a j) τ := by
  have hh := gauss G u a hg ha (current D m h t r s j)
  exact (hh.restrict_fibre (merge D h t r s) (merge_norm D)).fibreDominated (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes hp

theorem current_deriv (j : J n m h t r s) (z : JointSpace n Dᶜ.card h t r s) :
    (lifted D m h t r s).deriv j (field D G u a j) (z,τ) =
      current D m h t r s j (Form.mapCoeff ((graphFrame n m (h+r) (t+s)).deriv j)
        (source G u a) (ambient D (z,τ))) := by
  by_cases hk : Kept D j
  · let A := inclusion D h t r s m
    let l := current D m h t r s j
    let f := fun p => l (source G u a p)
    have hd : Form.DiffAt (source G u a) (ambient D (z,τ)) :=
      fun K => (gauss G u a hg ha (coeff K)).1 _ _ hp
    have hd' : DifferentiableAt ℝ f (A (z,τ)) := (gauss G u a hg ha l).1 _ _ hp
    rw [← Form.deriv_linear_apply _ _ _ hd]
    change (lifted D m h t r s).deriv j (f ∘ A) (z,τ) =
      (graphFrame n m (h+r) (t+s)).deriv j f (A (z,τ))
    obtain ⟨hr,hi⟩ := tangent_vectors D j hk
    simp only [Frame.deriv,fderiv_comp (f := A) (z,τ) hd' A.differentiableAt,
      A.fderiv,ContinuousLinearMap.comp_apply,lifted,A,inclusion_resolve D hr,inclusion_resolve D hi]
  · have he : proj D m h t r s (Pi.single j 1) = 0 := by
      funext i
      exact Pi.single_eq_of_ne (show i.val ≠ j from fun he => hk (he ▸ i.prop)) _
    have hz (x) : current D m h t r s j x = 0 := by
      simp [current,top,θ,ExteriorAlgebra.map_apply_ι,he]
    rw [show field D G u a j = fun _ => 0 from funext fun _ => hz _,Frame.deriv_const,hz]

theorem divergence (z : JointSpace n Dᶜ.card h t r s) :
    (∑ j, (lifted D m h t r s).deriv j (field D G u a j) (z,τ)) =
      top D m h t r s (source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) := by
  have he := G.lift.d_test u (p := ambient D (z,τ)) (a := a)
    (fun I => ((ha.1 I).differentiable (by simp)).differentiableAt) hp
  change Form.d _ (source G u a) _ = source G u (Form.d _ a) _ at he
  rw [← he,Form.d,Form.dOn,map_sum]
  exact Finset.sum_congr rfl fun j _ => current_deriv D u hg ha hp j z

omit hg ha hp in
theorem position_time_zero (i : PosDir n (h+r) (t+s)) :
    ((lifted D m h t r s).re (Sum.inlₗ i)).2 = 0 ∧
    ((lifted D m h t r s).im (Sum.inlₗ i)).2 = 0 := ⟨rfl,rfl⟩

omit hg ha hp in
theorem lifted_time (e : Fin m) :
    (lifted D m h t r s).re (time e) = (0,Pi.single e 1) ∧
    (lifted D m h t r s).im (time e) = 0 := by
  simp [lifted,resolve,tangentPoint,normalPoint,normalPos,graphFrame,time,Function.comp_def]
  exact ⟨rfl,rfl⟩

def flow (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (e : Fin m) (τ : Times m) :=
  ∫ z, field D G u a (time e) (z,τ)

theorem diff_flow (e : Fin m) : DifferentiableAt ℝ (flow D G u a e) τ :=
  (dominated D u hg ha hp (time e)).hasFDerivAt_integral.differentiableAt

theorem integrated :
    (∑ e, fderiv ℝ (flow D G u a e) τ (Pi.single e 1)) =
      ∫ z, top D m h t r s (source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) := by
  let F := lifted D m h t r s
  have hi (j : J n m h t r s) := (dominated D u hg ha hp j).integrable_frameDeriv F j
  simp_rw [← divergence D u hg ha hp]
  rw [integral_finsetSum _ (fun j _ => hi j),sum_graphDir]
  have hz (i : PosDir n (h+r) (t+s)) :=
    (dominated D u hg ha hp (Sum.inlₗ i)).integral_frameDeriv_fibre F (Sum.inlₗ i)
      (position_time_zero D i).1 (position_time_zero D i).2
  rw [Finset.sum_eq_zero (fun i _ => hz i),zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := (dominated D u hg ha hp (time e)).fderiv_integral_apply (Pi.single e 1)
  unfold flow
  rw [he]
  have hr : F.re (Sum.inrₗ e) = (0,Pi.single e 1) := (lifted_time D e).1
  have him : F.im (Sum.inrₗ e) = 0 := (lifted_time D e).2
  simp only [Frame.deriv,hr,him,map_zero,mul_zero,add_zero]
  rfl

end HTProof.Graph.Defect
end

module

public import HTProof.Universal.DefectAllCuts
public import HTProof.Universal.DefectSurfaceEdges

/-!
# Mixed current with a second marked clock

Section 7, U7. Differentiating the second current recovers the first
current of the differential. Both time insertions precede the test.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Second
open Grassmann MeasureTheory GraphDir
open scoped Classical

variable {n m h t r s k : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

def current (ω : Fin m) (D : Finset (Fin n)) (h t r s : ℕ) (j : J n m h t r s) :=
  Graph.Defect.current D m h t r s (time ω) ∘ₗ LinearMap.mulLeft ℂ (θ j)

def field (j : J n m h t r s) (z : Points D h t r s m) :=
  current ω D h t r s j (source G u a (ambient D z))

variable {a G} (hg : G.Connected) (ha : IsTestData a) {τ : Times m} (hp : τ ∈ posTimes m)

local instance jointBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

local instance jointHaar {p : ℕ} : (volume : Measure (JointSpace n p h t r s)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Positions n h t))
    (volume : Measure (Positions p r s))

include hg ha hp

theorem dominated (j : J n m h t r s) :
    FibreDominated volume (field ω D G u a j) τ := by
  have hh := gauss G u a hg ha (current ω D h t r s j)
  exact (hh.restrict_fibre (merge D h t r s) (merge_norm D)).fibreDominated (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes hp

theorem current_deriv (j : J n m h t r s) (z : JointSpace n Dᶜ.card h t r s) :
    (lifted D m h t r s).deriv j (field ω D G u a j) (z,τ) =
      current ω D h t r s j (Form.mapCoeff ((graphFrame n m (h+r) (t+s)).deriv j)
        (source G u a) (ambient D (z,τ))) := by
  by_cases hk : Kept D j
  · let A := inclusion D h t r s m
    let l := current ω D h t r s j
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
    have hz (x) : current ω D h t r s j x = 0 := by
      simp [current,Graph.Defect.current,top,θ,ExteriorAlgebra.map_apply_ι,he]
    rw [show field ω D G u a j = fun _ => 0 from funext fun _ => hz _,Frame.deriv_const,hz]

theorem divergence (z : JointSpace n Dᶜ.card h t r s) :
    (∑ j, (lifted D m h t r s).deriv j (field ω D G u a j) (z,τ)) =
      Graph.Defect.current D m h t r s (time ω) (source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) := by
  have he := G.lift.d_test u (p := ambient D (z,τ)) (a := a)
    (fun I => ((ha.1 I).differentiable (by simp)).differentiableAt) hp
  change Form.d _ (source G u a) _ = source G u (Form.d _ a) _ at he
  rw [← he,Form.d,Form.dOn,map_sum]
  exact Finset.sum_congr rfl fun j _ => current_deriv ω D u hg ha hp j z

def flow (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (e : Fin m) (τ : Times m) :=
  ∫ z, field ω D G u a (time e) (z,τ)

theorem diff_flow (e : Fin m) : DifferentiableAt ℝ (flow ω D G u a e) τ :=
  (dominated ω D u hg ha hp (time e)).hasFDerivAt_integral.differentiableAt

theorem integrated :
    (∑ e, fderiv ℝ (flow ω D G u a e) τ (Pi.single e 1)) =
      ∫ z, Graph.Defect.current D m h t r s (time ω) (source G u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) := by
  let F := lifted D m h t r s
  have hi (j : J n m h t r s) := (dominated ω D u hg ha hp j).integrable_frameDeriv F j
  simp_rw [← divergence ω D u hg ha hp]
  rw [integral_finsetSum _ (fun j _ => hi j),sum_graphDir]
  have hz (i : PosDir n (h+r) (t+s)) :=
    (dominated ω D u hg ha hp (Sum.inlₗ i)).integral_frameDeriv_fibre F (Sum.inlₗ i)
      (position_time_zero D i).1 (position_time_zero D i).2
  rw [Finset.sum_eq_zero (fun i _ => hz i),zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := (dominated ω D u hg ha hp (time e)).fderiv_integral_apply (Pi.single e 1)
  unfold flow
  rw [he]
  have hr : F.re (Sum.inrₗ e) = (0,Pi.single e 1) := (lifted_time D e).1
  have him : F.im (Sum.inrₗ e) = 0 := (lifted_time D e).2
  simp only [Frame.deriv,hr,him,map_zero,mul_zero,add_zero]
  rfl

omit hg ha hp in
theorem flow_self (a : TestForm n (h+r) (t+s)) (G : Graph n m) (τ : Times m) :
    flow ω D G u a ω τ = 0 := by
  simp [flow,field,current,Graph.Defect.current,← mul_assoc,θ_mul_self]

omit hg ha hp in
theorem flow_swap (a : TestForm n (h+r) (t+s)) (G : Graph n m) (e : Fin m) (τ : Times m) :
    flow ω D G u a e τ = -flow e D G u a ω τ := by
  rw [flow,flow,← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [field,current,Graph.Defect.current,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    ← mul_assoc]
  rw [θ_mul_θ_comm,neg_mul,map_neg]

end HTProof.Graph.Defect.Second
end

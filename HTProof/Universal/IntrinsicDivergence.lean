module

public import HTProof.Universal.IntrinsicProject

/-!
# Divergence on the mixed fibre with intrinsic fields

Section 7, U1 and U8(c). Use the full ambient derivative bounds, then
restrict to the defect before applying the closedness identity.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory GraphDir
open scoped Classical

variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

def field (j : J n m h t r s) (z : Points D h t r s m) :=
  current D m h t r s j (source G E u a (ambient D z))

variable {a G} (hg : G.Connected) (ha : IsTestData a) {τ : Times m} (hp : τ ∈ posTimes m)

local instance jointBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

local instance jointHaar {p : ℕ} : (volume : Measure (JointSpace n p h t r s)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Positions n h t))
    (volume : Measure (Positions p r s))

include hg ha hp

theorem dominated (j : J n m h t r s) :
    FibreDominated volume (field D G E u a j) τ := by
  have hh := gauss G E u a hg ha (current D m h t r s j)
  exact (hh.restrict_fibre (merge D h t r s) (merge_norm D)).fibreDominated (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes hp

theorem current_deriv (j : J n m h t r s) (z : JointSpace n Dᶜ.card h t r s) :
    (lifted D m h t r s).deriv j (field D G E u a j) (z,τ) =
      current D m h t r s j (Form.mapCoeff ((graphFrame n m (h+r) (t+s)).deriv j)
        (source G E u a) (ambient D (z,τ))) := by
  by_cases hk : Kept D j
  · let A := inclusion D h t r s m
    let l := current D m h t r s j
    let f := fun p => l (source G E u a p)
    have hd : Form.DiffAt (source G E u a) (ambient D (z,τ)) :=
      fun K => (gauss G E u a hg ha (coeff K)).1 _ _ hp
    have hd' : DifferentiableAt ℝ f (A (z,τ)) := (gauss G E u a hg ha l).1 _ _ hp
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
    rw [show field D G E u a j = fun _ => 0 from funext fun _ => hz _,Frame.deriv_const,hz]

theorem divergence (had : E ⊆ G.edgeSet D) (z : JointSpace n Dᶜ.card h t r s) :
    (∑ j, (lifted D m h t r s).deriv j (field D G E u a j) (z,τ)) =
      top D m h t r s (source G E u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) := by
  have he := d_source D G E u had (on_ambient D (z,τ)) hp ha
  rw [← he,Form.d,Form.dOn,map_sum]
  exact Finset.sum_congr rfl fun j _ => current_deriv D E u hg ha hp j z

def flow (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (e : Fin m) (τ : Times m) :=
  ∫ z, field D G E u a (GraphDir.time e) (z,τ)

theorem diff_flow (e : Fin m) : DifferentiableAt ℝ (flow D G E u a e) τ :=
  (dominated D E u hg ha hp (GraphDir.time e)).hasFDerivAt_integral.differentiableAt

theorem integrated (had : E ⊆ G.edgeSet D) :
    (∑ e, fderiv ℝ (flow D G E u a e) τ (Pi.single e 1)) =
      ∫ z, top D m h t r s (source G E u (Form.d (posFrame _ _ _) a) (ambient D (z,τ))) := by
  let F := lifted D m h t r s
  have hi (j : J n m h t r s) := (dominated D E u hg ha hp j).integrable_frameDeriv F j
  simp_rw [← divergence D E u hg ha hp had]
  rw [integral_finsetSum _ (fun j _ => hi j),sum_graphDir]
  have hz (i : PosDir n (h+r) (t+s)) :=
    (dominated D E u hg ha hp (Sum.inlₗ i)).integral_frameDeriv_fibre F (Sum.inlₗ i)
      (position_time_zero D i).1 (position_time_zero D i).2
  rw [Finset.sum_eq_zero (fun i _ => hz i),zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := (dominated D E u hg ha hp (GraphDir.time e)).fderiv_integral_apply (Pi.single e 1)
  unfold flow
  rw [he]
  have hr : F.re (Sum.inrₗ e) = (0,Pi.single e 1) := (lifted_time D e).1
  have him : F.im (Sum.inrₗ e) = 0 := (lifted_time D e).2
  simp only [Frame.deriv,hr,him,map_zero,mul_zero,add_zero]
  rfl

end HTProof.Graph.Defect.Intrinsic
end

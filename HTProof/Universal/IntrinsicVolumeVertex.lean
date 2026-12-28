module

public import HTProof.Universal.IntrinsicShift
public import HTProof.Universal.IntrinsicGraphValue

/-!
# Integration by parts for two-species amplitudes on the time cube
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
set_option maxHeartbeats 750000

open Grassmann GraphDir MeasureTheory
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

theorem graphValue_scale (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (L : ℝ) (c : ℂ) :
    graphValue D G E u (c • a) L = c * graphValue D G E u a L := by
  simp only [graphValue,positionFibre,positionKernel,Pi.smul_apply,map_smul,smul_mul_assoc,
    smul_eq_mul]
  simp_rw [mul_left_comm (normalization D h r * _) c,integral_const_mul]

variable (had : E ⊆ G.edgeSet D)
include had

theorem position_top {τ : Times m} (ht : ∀ e, 0 < τ e)
    (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) (x : Config D h t r s) :
    positionKernel D G E q a τ x =
      top D m h t r s (source G E q a (ambient D (x,τ))) := by
  rw [top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    projected D G E q a had (x,τ) ht,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
  rfl

variable (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))
  (hg : G.Connected) (ha : IsTestData a) (v : Fin n) (j : Fin (h+r))
  (hv : Allowed D h r (v,j))
include hg ha hv

theorem position_vertex {τ : Times m} (ht : ∀ e, 0 < τ e) :
    positionFibre D G E q.get (partialJet id [(v,j)] a) τ =
      ∑ e, -(G.lift.incidence e v : ℂ) * positionFibre D G E ((e,j)::q).get a τ := by
  have h₁ := positionKernel_integrable D G E q.get _
    hg had (ha.partialJet id [(v,j)]) τ ht
  have h₂ (e : Fin m) (_ : e ∈ Finset.univ) :=
    (positionKernel_integrable D G E ((e,j)::q).get a hg had ha τ ht).const_mul
      (G.lift.incidence e v : ℂ)
  simp only [positionFibre,neg_mul,Finset.sum_neg_distrib]
  simp only [← integral_const_mul]
  rw [eq_neg_iff_add_eq_zero,← integral_finsetSum _ h₂,
    ← integral_add h₁ (integrable_finsetSum _ h₂)]
  refine Eq.trans ?_ (integrated_wirt D G E had ht q a hg ha v j hv (top D m h t r s))
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [position_top D G E had ht,restricted_test D G E had,(edgeTest_deriv G E τ _ q ha v j _ ht).2]

theorem graphValue_vertex (hm : 0 < m) (hd : D.Nonempty) (hdim : 0 < h+t)
    (hc : 0 < r+s) {L : ℝ} (hL : 0 < L) :
    graphValue D G E q.get (partialJet id [(v,j)] a) L =
      ∑ e, -(G.lift.incidence e v : ℂ) * graphValue D G E ((e,j)::q).get a L := by
  simp only [graphValue,← integral_const_mul]
  rw [← integral_finsetSum _ fun e _ =>
    (positionFibre_integrable D G E ((e,j)::q).get _ hm hg hd had hdim hc ha hL).const_mul
      (-(G.lift.incidence e v : ℂ))]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ => ?_
  exact position_vertex D G E had q a hg ha v j hv (fun e => (hτ e (Set.mem_univ _)).1)

end HTProof.Graph.Defect.Intrinsic
end

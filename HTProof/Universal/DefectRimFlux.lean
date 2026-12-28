module

public import HTProof.Universal.DefectRimFibre
public import HTProof.Universal.DefectCornerIntegral

/-!
# Integrating the exterior upper mark

Section 7, U7. Summing the negative trace over possible exterior clocks
gives the oriented surface times its spare interval and the sign
from the position slots.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) {L : ℝ}

def frozenFlow (L : ℝ) (e : Fin m) (τ : Times m) :=
  ∫ z, positionKernel D G u a e (update τ e L) z

theorem frozen_eq (hL : 0 < L) (e : Fin m) {τ : Times m} (hτ : ∀ i, 0 < τ i) :
    frozenFlow D G u a L e τ = -flow D G u a e (update τ e L) := by
  have hp (i) : 0 < update τ e L i := by
    by_cases hi : i = e
    · simpa [hi] using hL
    · simpa [hi] using hτ i
  simp only [frozenFlow,position_eq D G u a e _ hp,integral_neg,flow]

theorem frozen_integrable (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (ha : IsTestData a) (hL : 0 < L) (e : Fin m) :
    IntegrableOn (frozenFlow D G u a L e) (cube m L) := by
  cases m with
  | zero => exact Fin.elim0 e
  | succ m =>
    let d : Diagram h t r s := ⟨n,m,k,D,hd,G,hg,a,ha,u⟩
    have hi := integrable_freeze d.vector e (slice_integrable d hc hL e)
    refine (hi.const_mul (-((-1 : ℂ)^d.positionDegree))).congr ?_
    filter_upwards [ae_restrict_mem (BoxTrace.measurableSet_region _ _)] with τ hτ
    rw [frozen_eq D G u a hL e (fun i => (hτ i (Set.mem_univ _)).1),Diagram.vector,
      neg_mul,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem frozen_sum (hL : 0 < L) :
    (∑ e, ∫ τ in cube m L, frozenFlow D G u a L e τ) =
      -(L : ℂ) * ((-1 : ℂ)^((h+t)*n+(r+s)*Dᶜ.card) * surface D G u a L) := by
  cases m with
  | zero => simp [surface,hL,rimFlux]
  | succ m =>
    let P := (h+t)*n+(r+s)*Dᶜ.card
    let F := fun e τ => (-1 : ℂ)^P * flow D G u a e τ
    rw [surface,ite_eq_left hL]
    change _ = -(L : ℂ) * ((-1 : ℂ)^P * rimFlux F L)
    rw [neg_mul,mul_left_comm,← sum_freeze F hL,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← integral_const_mul,← integral_neg]
    refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
    rw [frozen_eq D G u a hL e (fun i => (hτ i (Set.mem_univ _)).1)]
    simp only [F,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]

end HTProof.Graph.Defect.Rim
end

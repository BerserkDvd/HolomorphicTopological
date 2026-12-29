module

public import HTProof.Universal.DefectRimFibre
public import HTProof.Universal.DefectCornerIntegral

/-!
# The sum over the marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Mark an edge `e` of a graph with
vertices on the defect: insert the differential of its Schwinger time into the integrand and put its
time equal to `L`. The integral over the positions is the function `frozenFlow` of the times, which
does not depend on the time of `e`. It is integrable over the cube `(0, L]^m` of all times
(`frozen_integrable`).

By `frozen_sum` the sum over all edges `e` of its integrals over the cube is `-L` times the integral
`surface` over the upper faces of the cube, up to the sign from the number of the differentials of
the positions. The factor `L` is the integral over the time of `e`, on which `frozenFlow` does not
depend.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) {L : ℝ}

/-- The integral over the positions with the marked edge `e`, whose time is replaced by `L`, as a
function of the times `τ`. It does not depend on the time of `e`. -/
def frozenFlow (L : ℝ) (e : Fin m) (τ : Times m) :=
  ∫ z, positionKernel D G u a e (update τ e L) z

/-- The function `frozenFlow` is minus the flux in the direction of the time of `e`, at the time `L`
of `e`. -/
theorem frozen_eq (hL : 0 < L) (e : Fin m) {τ : Times m} (hτ : ∀ i, 0 < τ i) :
    frozenFlow D G u a L e τ = -flow D G u a e (update τ e L) := by
  have hp (i) : 0 < update τ e L i := by
    by_cases hi : i = e
    · simpa [hi] using hL
    · simpa [hi] using hτ i
  simp only [frozenFlow,position_eq D G u a e _ hp,integral_neg,flow]

/-- For a connected graph with a vertex on the defect the function `frozenFlow` is integrable over
the cube `(0, L]^m`. -/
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

/-- **The sum over the marked edge.** The sum over `e` of the integrals of `frozenFlow` over the
cube `(0, L]^m` is `-L` times the integral `surface` over the upper faces of the cube, up to the
sign from the number of the differentials of the positions. -/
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

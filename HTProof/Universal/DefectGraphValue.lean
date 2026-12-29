module

public import HTProof.Universal.DefectAllCuts

/-!
# The value of a graph as a function of the test form

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integral `graphValue` of a
graph with vertices on the defect at a scale `L` is additive in the test form (`graphValue_sum`),
since all integrals converge absolutely. It does not depend on the order of the derivatives in the
shifts (`graphValue_perm`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory

/-- **The value of a connected graph with an edge and with a vertex on the defect is additive in the
test form.** -/
theorem graphValue_sum {ι : Type} (S : Finset ι) (a : ι → TestForm n (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty)
    (hc : 0 < r+s) {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) {L : ℝ} (hL : 0 < L) :
    graphValue D G u (∑ i ∈ S, a i) L = ∑ i ∈ S, graphValue D G u (a i) L := by
  unfold graphValue
  rw [← integral_finsetSum S (fun i _ => positionFibre_integrable D G u _ hm hg hd hc (ha i) hL)]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ => ?_
  unfold positionFibre
  rw [← integral_finsetSum S (fun i _ =>
    positionKernel_integrable D G u _ hm hg hd hc (ha i) τ (fun j => (hτ j (Set.mem_univ _)).1))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [positionKernel,Finset.sum_apply,map_sum,Finset.sum_mul,Finset.mul_sum]

/-- The value of a graph does not depend on the order of the derivatives in the shifts. -/
theorem graphValue_perm (a : TestForm n (h+r) (t+s)) {u v : List (Fin m × Fin (h+r))}
    (hu : u.Perm v) (L : ℝ) : graphValue D G u.get a L = graphValue D G v.get a L := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p :=
    G.lift.zFactor_perm (by rwa [List.ofFn_get,List.ofFn_get]) p
  simp only [graphValue,positionFibre,positionKernel,he]

end HTProof.Graph.Defect
end

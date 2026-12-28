module

public import HTProof.Universal.IntrinsicAllCuts

/-!
# The coloured graph as a functional on tests

Section 7, U8(d). Use the absolute bounds on the position fibres
and the open time cube to distribute finite sums of test jets.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

open MeasureTheory

theorem graphValue_sum {ι : Type} (S : Finset ι) (a : ι → TestForm n (h+r) (t+s))
    (ha : ∀ i, IsTestData (a i)) (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hdim : 0 < h+t) (hc : 0 < r+s) {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) {L : ℝ} (hL : 0 < L) :
    graphValue D G E u (∑ i ∈ S, a i) L = ∑ i ∈ S, graphValue D G E u (a i) L := by
  unfold graphValue
  rw [← integral_finsetSum S (fun i _ => positionFibre_integrable D G E u _ hm hg hd had hdim hc (ha i) hL)]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ => ?_
  unfold positionFibre
  rw [← integral_finsetSum S (fun i _ =>
    positionKernel_integrable D G E u _ hg had (ha i) τ (fun j => (hτ j (Set.mem_univ _)).1))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [positionKernel,Finset.sum_apply,map_sum,Finset.sum_mul,Finset.mul_sum]

theorem graphValue_perm (a : TestForm n (h+r) (t+s)) {u v : List (Fin m × Fin (h+r))}
    (hu : u.Perm v) (L : ℝ) : graphValue D G E u.get a L = graphValue D G E v.get a L := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p := by
    let Y := fun i : Fin m × Fin (h+r) => -yCoord i.2 (G.lift.anchoredEdgeMap i.1 p)
    have hs (w : List (Fin m × Fin (h+r))) : (w.map Y).prod = ∏ j, Y (w.get j) := by
      rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    exact (hs u).symm.trans (((hu.map Y).prod_eq).trans (hs v))
  simp only [graphValue,positionFibre,positionKernel,he]

end HTProof.Graph.Defect.Intrinsic
end

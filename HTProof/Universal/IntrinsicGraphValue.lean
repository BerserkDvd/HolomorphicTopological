module

public import HTProof.Universal.IntrinsicAllCuts

/-!
# The integral of a graph as a functional of the test form

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

The number `graphValue D G E u a L` of `IntrinsicClockAction.lean` is the integral of a graph with
the defect vertices `D`, the defect edges `E` and the test form `a`, first over the positions and
then over the Schwinger times in `(0, L]`. The word `u` lists derivatives in the shifts. Such
integrals occur for the graphs in which a subgraph is contracted to a vertex, with sums of
derivatives of the test form.

* `graphValue_sum`: the integral is additive in the test form, for a connected graph with an edge
  and a vertex on the defect. The dimension and the codimension of the defect are positive. The
  proof uses that the integrals over the positions and over the times converge absolutely.
* `graphValue_perm`: it does not depend on the order of the derivatives in the shifts.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

open MeasureTheory

/-- The integral of a connected graph is additive in the test form, for finite sums. The graph has
an edge and a vertex on the defect, and the dimension and the codimension of the defect are
positive. -/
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

/-- The integral of a graph does not depend on the order of the derivatives in the shifts. -/
theorem graphValue_perm (a : TestForm n (h+r) (t+s)) {u v : List (Fin m × Fin (h+r))}
    (hu : u.Perm v) (L : ℝ) : graphValue D G E u.get a L = graphValue D G E v.get a L := by
  have he (p : GraphSpace n m (h+r) (t+s)) : G.lift.zFactor u.get p = G.lift.zFactor v.get p :=
    G.lift.zFactor_perm (by rwa [List.ofFn_get,List.ofFn_get]) p
  simp only [graphValue,positionFibre,positionKernel,he]

end HTProof.Graph.Defect.Intrinsic
end

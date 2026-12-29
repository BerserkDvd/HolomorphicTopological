module

public import HTProof.Universal.IntrinsicBinary
public import HTProof.Universal.IntrinsicConcentration

/-!
# The anomaly at a positive scale, for a defect of any dimension

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The codimension of the defect
is positive. Its dimension may be zero.

The anomaly of a graph at a scale `L > 0` is the limit of its lower faces. The theorem
`Diagram.reduction` says that it is the contribution `collision` of the whole graph plus the sum
`Diagram.cuts` of the contributions of the proper sets of vertices, except in one case.

* If there are no defect edges, this is the theorem of `DefectAllCuts.lean`, where all edges are
  bulk edges.
* If the graph has a defect edge and is tight, the anomaly is the contribution of the whole graph at
  every scale.
* If the product of the propagators is identically zero, so are all terms.

In the remaining case, `Diagram.Residual`, the graph has a defect edge, `τ(Γ) > 0`, and the product
of the propagators is not identically zero. Then the equation says nothing. For a defect of positive
dimension this case is treated in `IntrinsicAllCuts.lean`. The same is stated for finite sums of
graphs (`Series.reduction`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ}

/-- The case which `reduction` does not treat: the product of the propagators is not identically
zero, `τ(Γ) > 0`, and there is a defect edge. -/
def Residual : Prop := d.Survives ∧ 0 < d.excess ∧ d.E.Nonempty

/-- The sum of the contributions of all proper sets of vertices for a graph without defect edges,
and zero for a graph with a defect edge. -/
def cuts (hc : 0 < r+s) (L : ℝ) :=
  if d.E = ∅ then allCuts d.D d.G h t r s hc d.q d.a L else 0

/-- **The anomaly of a graph at the scale `L`** is the contribution of the whole graph plus the sum
`cuts`, except in the case `Residual`. In this case the anomaly stands on both sides, and the other
terms are zero. -/
theorem reduction (hc : 0 < r+s) (hL : 0 < L) :
    d.anomaly L = d.collision + d.cuts hc L +
      if d.Residual then d.anomaly L else 0 := by
  by_cases he : d.E = ∅
  · rw [cuts,ite_eq_left he,ite_eq_right (fun h => h.2.2.ne_empty he : ¬d.Residual),add_zero]
    exact d.cuts_empty hc he hL
  rw [cuts,ite_eq_right he,add_zero]
  by_cases hv : d.Survives
  · rcases (d.excess_nonneg hv).eq_or_lt with hz|hz
    · have h₁ : d.E = d.G.edgeSet d.D := by
        obtain ⟨_,hq,hp,z,hn⟩ := hv
        exact Intrinsic.selection d.D d.G hq hp hc z d.allowed hn
      have ht : d.Tight := ⟨hz.symm,h₁,d.sparse_of_survives hv⟩
      rw [ite_eq_right (fun h => h.2.1.ne hz : ¬d.Residual),add_zero,d.anomaly_tight hc ht hL]
    · have hr : d.Residual := ⟨hv,hz,Finset.nonempty_iff_ne_empty.mpr he⟩
      rw [ite_eq_left hr,d.collision_zero hc (fun ht => hz.ne ht.1.symm),zero_add]
  · rw [ite_eq_right (fun h => hv h.1 : ¬d.Residual),add_zero,d.anomaly_zero hv hL]
    have he : Tendsto d.anomaly (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hp =>
        (d.anomaly_zero hv hp).symm)
    exact tendsto_nhds_unique he (d.collapse hc)

end Diagram

namespace Series
variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)
  (hc : 0 < r+s) {L : ℝ}

/-- The sum of `Diagram.cuts` over a finite sum of graphs with coefficients in a vector space. -/
def cuts (L : ℝ) := eval (fun d => d.cuts hc L) x

/-- The anomaly of those graphs in a finite sum which are in the case `Diagram.Residual`. -/
def residual (L : ℝ) :=
  ∑ d ∈ x.support.filter (fun d => d.Residual), d.anomaly L • x d

include hc in
/-- At every scale the anomaly of the tight graphs in a finite sum is the contribution of the whole
graphs. -/
theorem critical_eq (hL : 0 < L) : x.critical L = x.collision := by
  rw [x.collision_eq hc,Finset.sum_filter]
  change (∑ d ∈ x.support, (if d.Tight then d.anomaly L else 0) • x d) = _
  refine Finset.sum_congr rfl fun d _ => ?_
  split
  · next ht => rw [d.anomaly_tight hc ht hL]
  · rw [zero_smul]

/-- The anomaly of a finite sum of graphs at the scale `L` is the contribution of the whole graphs
plus that of the proper sets of vertices of the graphs without defect edges, plus the anomaly of the
graphs in the case `Diagram.Residual`. -/
theorem reduction (hL : 0 < L) :
    x.anomaly L = x.collision + x.cuts hc L + x.residual L := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,cuts,residual,he,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs => rw [d.reduction hc hL,add_smul,add_smul]
  split <;> simp

end Series
end HTProof.Graph.Defect.Intrinsic
end

module

public import HTProof.Universal.IntrinsicTail

/-!
# The anomaly of a tight graph does not depend on the scale

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The defect is smaller than the
bulk. Let `V_e` be the components of the flux of a graph with defect edges, on the space of its
times. Two edges `e` and `f` are linked if `t_f V_e = t_e V_f` at all positive times (`Linked`). All
edges of a set of vertices with `τ = 0` are linked.

* `exterior_zero`: the integral of `V_e` over subsets of the face `t_e = ε` tends to zero for
  `ε → 0`, if at each of their points an edge which is linked to `e` has a time of at least `c`, for
  a fixed `c > 0`.
* `lower_difference`: so if `e` is linked to all edges, the difference of the integrals over the
  lower faces `t_e = ε` of the boxes `[ε,L]` and `[ε,c]` tends to zero.
* `anomaly_linked`, `anomaly_tight`: if all edges are linked, in particular for a tight graph, the
  anomaly at every scale `L` is the contribution `collision` of the whole graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
namespace Diagram
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ}
variable (hc : 0 < r+s)
include hc

/-- The integral of the flux over a subset `R ε` of the face `t_e = ε` tends to zero for `ε → 0`, if
at every point of these sets an edge which is linked to `e` has a time of at least `c > 0`. -/
theorem exterior_zero (hL : 0 < L) (hp : 0 < c) (e : Fin (d.m+1))
    (R : ℝ → Set (Times d.m))
    (hm : ∀ ε, MeasurableSet (R ε)) (hb : ∀ ε, R ε ⊆ timeBox d.m ε L)
    (hr : ∀ ε, ∀ x ∈ R ε, ∃ f, d.Linked e f ∧
      c ≤ Fin.insertNth (α := fun _ => ℝ) e ε x f) :
    Tendsto (fun ε => ∫ x in R ε, d.vector e (Fin.insertNth (α := fun _ => ℝ) e ε x))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := d.linked_bound hc hL hp
  let ρ := exponent d.m
  let B := fun x : Times d.m => ∏ i, x i ^ ρ
  have hρ : 0 < ρ + 1 := by have := exponent_gt d.m; unfold ρ; linarith
  have ht : Tendsto (fun ε : ℝ => (C * ε ^ (ρ+1)) * ∫ x in cube d.m L, B x)
      (𝓝[>] 0) (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 (ρ+1) (.inr hρ.le)).tendsto
    simpa only [Real.zero_rpow hρ.ne',mul_zero,zero_mul] using
      ((hpow.const_mul C).mul_const (∫ x in cube d.m L, B x)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioc_mem_nhdsGT hL] with ε hε
  have hs : R ε ⊆ cube d.m L :=
    fun x hx i _ => ⟨hε.1.trans_le ((hb ε hx).1 i),(hb ε hx).2 i⟩
  have hi : IntegrableOn (fun x => C * ε ^ (ρ+1) * B x) (cube d.m L) volume :=
    (integrableOn_prod_rpow_Ioc d.m (exponent_gt d.m) hL.le).const_mul _
  refine (norm_integral_le_of_norm_le (hi.mono_set hs)
    ((ae_restrict_iff' (hm ε)).mpr (.of_forall fun x hx =>
      h e ε hε.1 hε.2 x (hs hx) (hr ε x hx)))).trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_set hi ?_ (.of_forall hs)
  have hmeas : MeasurableSet (cube d.m L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  filter_upwards [ae_restrict_mem hmeas] with x hx
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hε.1.le _)) (Finset.prod_nonneg
    fun i _ => Real.rpow_nonneg (hx i (Set.mem_univ _)).1.le _)

/-- If `e` is linked to all edges, the part of the lower face `t_e = ε` on which some other time is
larger than `c` does not contribute to the limit `ε → 0`. -/
theorem lower_difference (hL : 0 < L) (hp : 0 < c) (hle : c ≤ L)
    (e : Fin (d.m+1)) (he : ∀ f, d.Linked e f) :
    Tendsto (fun ε => d.boxFace ε L e ε - d.boxFace ε c e ε) (𝓝[>] 0) (𝓝 0) := by
  let R := fun ε => timeBox d.m ε L \ timeBox d.m ε c
  have hr (ε) (x) (hx : x ∈ R ε) :
      ∃ f, d.Linked e f ∧ c ≤ Fin.insertNth (α := fun _ => ℝ) e ε x f := by
    have hn : ¬∀ i, x i ≤ c := fun hv => hx.2 ⟨hx.1.1,hv⟩
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨_,he (e.succAbove i),by simpa only [Fin.insertNth_apply_succAbove] using hi.le⟩
  refine (d.exterior_zero hc hL hp e R (fun _ => measurableSet_Icc.diff measurableSet_Icc)
    (fun _ _ hx => hx.1) hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp' : 0 < ε := hε
  have hi : ContinuousOn (fun x : Times d.m =>
      d.vector e (Fin.insertNth (α := fun _ => ℝ) e ε x)) (timeBox d.m ε L) := by
    intro x hx
    have hv := d.vector_diff e (insertNth_pos e hp' (t' := x) (fun i => hp'.trans_le (hx.1 i)))
    exact (hv.continuousAt.comp (Continuous.finInsertNth (A := fun _ => ℝ) e
      continuous_const continuous_id).continuousAt).continuousWithinAt
  exact setIntegral_sdiff measurableSet_Icc hi.integrableOn_Icc
    (Set.Icc_subset_Icc_right (fun _ => hle))

/-- If all edges are linked, the anomaly at every scale is the contribution of the whole graph. -/
theorem anomaly_linked (hl : ∀ e f, d.Linked e f) (hL : 0 < L) :
    d.anomaly L = d.collision := by
  have hu : ∀ᶠ c in 𝓝[>] (0 : ℝ), d.anomaly c = d.anomaly L := by
    filter_upwards [Ioc_mem_nhdsGT hL] with c hc'
    have hz := tendsto_finsetSum Finset.univ fun e _ =>
      d.lower_difference hc hL hc'.1 hc'.2 e (hl e)
    simp only [Finset.sum_sub_distrib,Finset.sum_const_zero] at hz
    exact (sub_eq_zero.mp (tendsto_nhds_unique
      ((d.lower_limit hc hL).sub (d.lower_limit hc hc'.1)) hz)).symm
  exact (tendsto_nhds_unique ((d.collapse hc).congr' hu) tendsto_const_nhds).symm

/-- **The anomaly of a tight graph** is the contribution of the whole graph, at every scale `L`. -/
theorem anomaly_tight (ht : d.Tight) (hL : 0 < L) : d.anomaly L = d.collision :=
  d.anomaly_linked hc (fun _ _ => d.tight_link ht.1 (by simp [edgeList]) (by simp [edgeList])) hL

end Diagram
end HTProof.Graph.Defect.Intrinsic
end

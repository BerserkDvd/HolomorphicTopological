module

public import HTProof.Universal.IntrinsicPureLimit
public import HTProof.Universal.IntrinsicInducedLimit

/-!
# Local differential operators in the two-species flux

Section 7, U8(d). Each contributing cluster admits an absolutely
integrable density obtained by applying its own local differential
operator to the test form. With the exterior clocks bounded away from
zero the trace formula holds on every proper connected cut. It needs no
maximality condition there.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ} {C : Finset (Fin d.n)}

def insertion (C : Finset (Fin d.n)) : Density (d.G.edgeSet C) := fun τ =>
  if H : tau d.D d.G d.E C h t r s = 0 ∧ C.Nonempty ∧ ∀ i, 0 < τ i then
    d.relativeFactor C * localValue (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C)
      (d.G.innerWord C d.q).get (d.fixed_probe C H.1 H.2.1 τ H.2.2).choose
  else 0

variable (hp₀ : 0 < h+t) (hc : 0 < r+s)
include hp₀ hc

theorem insertion_limit (ht : tau d.D d.G d.E C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (d.insertion C τ)) := by
  have hh := d.fixed_probe C ht hn τ hτ
  rw [insertion,dite_eq_left ⟨ht,hn,hτ⟩]
  exact ((probe_limit _ hh.choose hg (inner_allowed d.D d.G d.E C d.allowed) hp₀ hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh.choose_spec a ha).symm)

theorem insertion_slices (ht : tau d.D d.G d.E C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) : d.SliceLimit (d.G.edgeSet C) (d.insertion C) :=
  fun τ hτ => (d.insertion_limit hp₀ hc ht hn hg τ hτ).congr' (eventually_nhdsWithin_of_forall
    fun _ ha => (d.fixed_eq τ hτ ha).symm)

theorem cluster_slices (ha : d.Cluster C) : d.SliceLimit (d.G.edgeSet C) (d.insertion C) := by
  obtain ⟨e,he⟩ := ha.edges
  exact d.insertion_slices hp₀ hc ha.tight ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩ (d.cluster_inner hc ha).1

theorem insertion_integrable (hL : 0 < L) (ha : d.Cluster C) :
    IntegrableOn (d.insertion C) (BoxTrace.cube _ L) :=
  d.slice_integrable hp₀ hc (d.mem_blocks.mp (d.block_of_cluster ha)).2 hL (d.cluster_slices hp₀ hc ha)

theorem anomaly_insertions (hL : 0 < L) :
    d.anomaly L = d.collision +
      ∑ C ∈ d.clusters, ∫ τ in BoxTrace.cube _ L, d.insertion C τ := by
  refine d.anomaly_of_clusters hp₀ hc hL d.insertion fun C h τ hτ => ?_
  exact (d.cluster_slices hp₀ hc (d.mem_clusters.mp h) τ hτ).congr'
    (eventually_nhdsWithin_of_forall fun _ ha => d.fixed_eq τ hτ ha)

theorem trace_insertion (hc' : 0 < c) (hl : c < L) (ha : C ∈ d.connectedCuts) :
    d.traceAt (d.G.edgeSet C) L c = ∫ τ in window (d.G.edgeSet C) c L, d.insertion C τ := by
  let S := d.G.edgeSet C
  have hL := hc'.trans hl
  by_cases ht : tau d.D d.G d.E C h t r s = 0 ∧ C.Nonempty
  case neg =>
    have hz := (d.separated_trace hp₀ hc hc' hl
      (d.G.edgeSet_proper d.connected (d.mem_cuts.mp ha).1)).2
    have hn : S ∉ d.blocks := by
      intro hs
      have h := (d.cluster_iff ha).mpr hs
      obtain ⟨e,he⟩ := h.edges
      exact ht ⟨h.tight,_,((d.G.mem_edgeSet C e).mp he).1⟩
    have he : d.insertion C = 0 := funext fun _ => dite_eq_right (fun h => ht ⟨h.1,h.2.1⟩)
    rw [hz hn,he]
    simp
  let x := fun i => if i ∈ S then (0 : ℝ) else c
  let y := fun _ : Fin (d.m+1) => L
  have hx : zeros x = S := by
    ext i
    by_cases h : i ∈ S <;> simp [mem_zeros,x,h,hc'.ne']
  have hv : Valid L x y := by
    intro i
    by_cases h : i ∈ S
    · simpa only [x,y,ite_eq_left h] using And.intro (le_refl (0 : ℝ)) (And.intro hL le_rfl)
    · simpa only [x,y,ite_eq_right h] using And.intro hc'.le (And.intro hl le_rfl)
  have he : exterior S x y = window S c L := by
    rw [exterior,show (fun i : ↥(Sᶜ) => x i) = fun _ => c from
      funext fun i => ite_eq_right (Finset.mem_compl.mp i.prop)]
    rfl
  have hm := d.inner_of_slices hc hL hv hx (d.insertion_slices hp₀ hc ht.1 ht.2 (d.mem_cuts.mp ha).2)
  rw [mass,ite_eq_left hx.ge,← show exterior S x y = region (fun i : ↥(Sᶜ) => x i) (fun i => y i) from rfl,he] at hm
  have hh := d.sliced_eq hc hL hv hx
  rw [he] at hh
  apply Tendsto.limUnder_eq
  refine (hm.congr' hh.symm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a h
  refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
  exact d.fixed_eq τ (fun i => hc'.trans (hτ i (Set.mem_univ _)).1) h

theorem traces_insertions (hc' : 0 < c) (hl : c < L) :
    d.traces L c = ∑ C ∈ d.connectedCuts, ∫ τ in window (d.G.edgeSet C) c L, d.insertion C τ :=
  Finset.sum_congr rfl fun _ ha => d.trace_insertion hp₀ hc hc' hl ha

theorem residue_insertion (hL : 0 < L) (ha : d.Cluster C) :
    d.residue (d.G.edgeSet C) L = ∫ τ in BoxTrace.cube _ L, d.insertion C τ := by
  let S := d.G.edgeSet C
  have hz : d.G.edgeSet C ⊆ zeros (0 : Times (d.m+1)) := fun i _ => (mem_zeros i).mpr rfl
  rw [residue,weakMass]
  simp only [mass,ite_eq_left hz]
  obtain ⟨B,hi,hb⟩ := (d.weak_cut hp₀ hc hL (d.block_of_cluster ha)).1
  refine Tendsto.limUnder_eq (tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (BoxTrace.cube _ L)) (F := cut d.faces L S) (f := d.insertion C)
    B (hb.mono (fun _ h => h.1.aestronglyMeasurable)) (hb.mono (fun _ h => h.2)) hi ?_)
  filter_upwards [ae_restrict_mem (measurableSet_region _ _)] with τ hτ
  have hp (i) := (hτ i (Set.mem_univ _)).1
  refine (d.cluster_slices hp₀ hc ha τ hp).congr' ?_
  have hw : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, a < τ i := eventually_all.mpr fun i => by
    filter_upwards [Ioo_mem_nhdsGT (hp i)] with a h using h.2
  filter_upwards [hw] with a h
  exact (Set.indicator_of_mem (show τ ∈ window S a L from
    fun i u => ⟨h i,(hτ i u).2⟩) (slicedInner d.faces S a)).symm

end HTProof.Graph.Defect.Intrinsic.Diagram
end

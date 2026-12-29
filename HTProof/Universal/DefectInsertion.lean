module

public import HTProof.Universal.DefectBulkLimit
public import HTProof.Universal.DefectCuts

/-!
# The collision of a set of vertices as a function of the other times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a nonempty set of
vertices of a graph `Γ`, such that `Γ[C]` is connected and `τ(Γ[C]) = 0`. An edge is in `C` if both
its ends are, and outside `C` otherwise. Fix positive Schwinger times of the edges outside `C`. The
flux of the graph in the direction of the time of an edge is the integral over the positions with
the differential of this time inserted (`flow`). The integral of the flux over the upper faces of
the cube `(0, a]` of the times of the edges in `C` has a limit for `a → 0`. This limit is the value
of the function `insertion C` at the times of the edges outside `C` (`insertion_limit`).

* `anomaly_insertions`: the limit of the lower faces in U8(d) at the scale `L` is the term
  `collision` of the whole graph plus the integrals of `insertion C` over the times of the edges
  outside `C` in `(0, L]`, summed over the sets `C` in `clusters`. These are the proper sets of
  vertices which can contribute (`Cluster`). The integrals converge absolutely
  (`insertion_integrable`).
* `trace_insertion`: let `C` be any proper set of vertices with connected induced graph (`cuts`),
  and let the times of the edges outside `C` lie in `(c, L]` with `c > 0`. The integral over these
  times has a limit for `a → 0` as well, and this limit is the integral of `insertion C`. The sum
  over all these sets is in `traces_insertions`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ} {C : Finset (Fin d.n)}

/-- The contribution of the collision of the vertices in `C`, as a function of the times of the
edges outside `C`: the factor `relativeFactor` times the limit `localValue` of the graph induced on
`C`, for a test form as in `fixed_probe`. The function is defined to be zero unless `C` is not
empty, `τ(Γ[C]) = 0`, and all times are positive. -/
def insertion (C : Finset (Fin d.n)) : Density (d.G.edgeSet C) := fun τ =>
  if H : tau d.D d.G C h t r s = 0 ∧ C.Nonempty ∧ ∀ i, 0 < τ i then
    d.relativeFactor C * localValue (innerMarks d.D C) (d.G.induced C)
      (d.G.innerWord C d.q).get (d.fixed_probe C H.1 H.2.1 τ H.2.2).choose
  else 0

variable (hc : 0 < r+s)
include hc

/-- At fixed positive times `τ` of the edges outside `C`, the integral of the flux over the upper
faces of the cube of the times of the edges in `C` tends to `insertion C τ`. -/
theorem insertion_limit (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (d.insertion C τ)) := by
  have hh := d.fixed_probe C ht hn τ hτ
  rw [insertion,dite_eq_left ⟨ht,hn,hτ⟩]
  exact ((probe_limit _ _ _ hh.choose hg hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh.choose_spec a ha).symm)

/-- For a nonempty set `C` of vertices with `τ(Γ[C]) = 0` and connected induced graph the function
`insertion C` is the pointwise limit in the sense of `SliceLimit`. -/
theorem insertion_slices (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) : d.SliceLimit (d.G.edgeSet C) (d.insertion C) :=
  fun τ hτ => (d.insertion_limit hc ht hn hg τ hτ).congr' (eventually_nhdsWithin_of_forall
    fun _ ha => (d.fixed_eq τ hτ ha).symm)

/-- For `C` in `clusters` the function `insertion C` is the pointwise limit in the sense of
`SliceLimit`. -/
theorem cluster_slices (ha : d.Cluster C) : d.SliceLimit (d.G.edgeSet C) (d.insertion C) := by
  obtain ⟨e,he⟩ := ha.edges
  exact d.insertion_slices hc ha.tight ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩ (d.cluster_inner ha).1

/-- For `C` in `clusters` the function `insertion C` is integrable over the cube `(0, L]` of the
times of the edges outside `C`. -/
theorem insertion_integrable (hL : 0 < L) (ha : d.Cluster C) :
    IntegrableOn (d.insertion C) (BoxTrace.cube _ L) :=
  d.slice_integrable hc (d.mem_blocks.mp (d.block_of_cluster ha)).2 hL (d.cluster_slices hc ha)

/-- **The limit of the lower faces at the scale `L`** is the term of the whole graph plus the sum
over the sets `C` in `clusters` of the integrals of `insertion C`. -/
theorem anomaly_insertions (hL : 0 < L) :
    d.anomaly L = d.collision +
      ∑ C ∈ d.clusters, ∫ τ in BoxTrace.cube _ L, d.insertion C τ := by
  refine d.anomaly_of_clusters hc hL d.insertion fun C h τ hτ => ?_
  exact (d.cluster_slices hc (d.mem_clusters.mp h) τ hτ).congr'
    (eventually_nhdsWithin_of_forall fun _ ha => d.fixed_eq τ hτ ha)

/-- Let `C` be a proper set of vertices with connected induced graph, and let the times of the edges
outside `C` lie in `(c, L]`. The limit for small times of the edges in `C` is the integral of
`insertion C` over these times. -/
theorem trace_insertion (hc' : 0 < c) (hl : c < L) (ha : C ∈ d.cuts) :
    d.traceAt (d.G.edgeSet C) L c = ∫ τ in window (d.G.edgeSet C) c L, d.insertion C τ := by
  let S := d.G.edgeSet C
  have hL := hc'.trans hl
  by_cases ht : tau d.D d.G C h t r s = 0 ∧ C.Nonempty
  case neg =>
    have hz := (d.separated_trace hc hc' hl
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
  have hm := d.inner_of_slices hc hL hv hx (d.insertion_slices hc ht.1 ht.2 (d.mem_cuts.mp ha).2)
  rw [mass,ite_eq_left hx.ge,← show exterior S x y = region (fun i : ↥(Sᶜ) => x i) (fun i => y i) from rfl,he] at hm
  have hh := d.sliced_eq hc hL hv hx
  rw [he] at hh
  apply Tendsto.limUnder_eq
  refine (hm.congr' hh.symm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a h
  refine setIntegral_congr_fun (measurableSet_region _ _) fun τ hτ => ?_
  exact d.fixed_eq τ (fun i => hc'.trans (hτ i (Set.mem_univ _)).1) h

/-- For every proper set `C` of vertices with connected induced graph take the limit for small times
of the edges in `C`, with the times of the other edges in `(c, L]`. The sum of these limits is the
sum of the integrals of `insertion C`. -/
theorem traces_insertions (hc' : 0 < c) (hl : c < L) :
    d.traces L c = ∑ C ∈ d.cuts, ∫ τ in window (d.G.edgeSet C) c L, d.insertion C τ :=
  Finset.sum_congr rfl fun _ ha => d.trace_insertion hc hc' hl ha

/-- For `C` in `clusters` the term `residue` is the integral of `insertion C` over all times in
`(0, L]` of the edges outside `C`. -/
theorem residue_insertion (hL : 0 < L) (ha : d.Cluster C) :
    d.residue (d.G.edgeSet C) L = ∫ τ in BoxTrace.cube _ L, d.insertion C τ := by
  let S := d.G.edgeSet C
  have hz : d.G.edgeSet C ⊆ zeros (0 : Times (d.m+1)) := fun i _ => (mem_zeros i).mpr rfl
  rw [residue,weakMass]
  simp only [mass,ite_eq_left hz]
  obtain ⟨B,hi,hb⟩ := (d.weak_cut hc hL (d.block_of_cluster ha)).1
  refine Tendsto.limUnder_eq (tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (BoxTrace.cube _ L)) (F := cut d.faces L S) (f := d.insertion C)
    B (hb.mono (fun _ h => h.1.aestronglyMeasurable)) (hb.mono (fun _ h => h.2)) hi ?_)
  filter_upwards [ae_restrict_mem (measurableSet_region _ _)] with τ hτ
  have hp (i) := (hτ i (Set.mem_univ _)).1
  refine (d.cluster_slices hc ha τ hp).congr' ?_
  have hw : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, a < τ i := eventually_all.mpr fun i => by
    filter_upwards [Ioo_mem_nhdsGT (hp i)] with a h using h.2
  filter_upwards [hw] with a h
  exact (Set.indicator_of_mem (show τ ∈ window S a L from
    fun i u => ⟨h i,(hτ i u).2⟩) (slicedInner d.faces S a)).symm

end HTProof.Graph.Defect.Diagram
end

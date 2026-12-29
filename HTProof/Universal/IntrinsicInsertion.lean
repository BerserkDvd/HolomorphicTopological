module

public import HTProof.Universal.IntrinsicCuts
public import HTProof.Universal.IntrinsicInducedLimit
public import HTProof.Universal.IntrinsicPureLimit

/-!
# The contribution of a subgraph as an integral over the other times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The dimension and the
codimension of the defect are positive.

Let `C` be a set of vertices with `τ(Γ[C]) = 0` and with a connected induced graph. Fix positive
Schwinger times of the edges outside `C`, and let the times of the edges in `C` go to zero together.
Then the integral over the faces of the edges in `C` converges to the function `insertion C` of the
other times (`insertion_limit`).

* `anomaly_insertions`: the anomaly of the graph at the scale `L`, the limit of its lower faces, is
  the contribution of the whole graph plus the sum over the proper tight sets `C` in `clusters` of
  the integrals of `insertion C` over the times in `(0, L]`. These integrals converge absolutely
  (`insertion_integrable`).
* `trace_insertion`: for every proper set `C` with a connected induced graph, if the other times are
  kept in `(c, L]` with `c > 0`, the limit of the integral over the faces is the integral of
  `insertion C`.
* `residue_insertion`: for `C` in `clusters` this holds with `(0, L]`, if the other times are only
  required to be larger than the scale of the times of the edges in `C`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) {L c : ℝ} {C : Finset (Fin d.n)}

/-- The contribution of the set `C` of vertices at fixed times of the edges outside `C`: the limit
of the integral over the faces of the edges in `C`, if their times go to zero together
(`insertion_limit`). It is `relativeFactor` times the functional `localValue` of the induced graph
at the test form of `fixed_probe`. It is defined to be zero unless `τ(Γ[C]) = 0`, `C` is not empty
and the times are positive. -/
def insertion (C : Finset (Fin d.n)) : Density (d.G.edgeSet C) := fun τ =>
  if H : tau d.D d.G d.E C h t r s = 0 ∧ C.Nonempty ∧ ∀ i, 0 < τ i then
    d.relativeFactor C * localValue (innerMarks d.D C) (d.G.induced C) (innerSpecies d.G d.E C)
      (d.G.innerWord C d.q).get (d.fixed_probe C H.1 H.2.1 τ H.2.2).choose
  else 0

variable (hp₀ : 0 < h+t) (hc : 0 < r+s)
include hp₀ hc

/-- **The limit at fixed positive times of the other edges.** The integral over the faces of the
edges in `C` at the scale `a` tends to `insertion C` for `a → 0`, if `τ(Γ[C]) = 0` and the induced
graph is connected. -/
theorem insertion_limit (ht : tau d.D d.G d.E C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (d.insertion C τ)) := by
  have hh := d.fixed_probe C ht hn τ hτ
  rw [insertion,dite_eq_left ⟨ht,hn,hτ⟩]
  exact ((probe_limit _ hh.choose hg (inner_allowed d.D d.G d.E C d.allowed) hp₀ hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh.choose_spec a ha).symm)

/-- The limit `insertion_limit` for all positive times of the other edges, in the form `SliceLimit`
which is used to integrate over these times. -/
theorem insertion_slices (ht : tau d.D d.G d.E C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) : d.SliceLimit (d.G.edgeSet C) (d.insertion C) :=
  fun τ hτ => (d.insertion_limit hp₀ hc ht hn hg τ hτ).congr' (eventually_nhdsWithin_of_forall
    fun _ ha => (d.fixed_eq τ hτ ha).symm)

/-- The limit `insertion_slices` for the proper tight sets in `clusters`. -/
theorem cluster_slices (ha : d.Cluster C) : d.SliceLimit (d.G.edgeSet C) (d.insertion C) := by
  obtain ⟨e,he⟩ := ha.edges
  exact d.insertion_slices hp₀ hc ha.tight ⟨_,((d.G.mem_edgeSet C e).mp he).1⟩ (d.cluster_inner hc ha).1

/-- For a proper tight set `C` in `clusters` the contribution `insertion C` is absolutely integrable
over the times in `(0, L]` of the other edges. -/
theorem insertion_integrable (hL : 0 < L) (ha : d.Cluster C) :
    IntegrableOn (d.insertion C) (BoxTrace.cube _ L) :=
  d.slice_integrable hp₀ hc (d.mem_blocks.mp (d.block_of_cluster ha)).2 hL (d.cluster_slices hp₀ hc ha)

/-- **Statement U8(d) as a sum over subgraphs.** The anomaly at the scale `L` is the contribution of
the whole graph plus the sum over the proper tight sets `C` in `clusters` of the integrals of
`insertion C` over the times in `(0, L]` of the edges outside `C`. -/
theorem anomaly_insertions (hL : 0 < L) :
    d.anomaly L = d.collision +
      ∑ C ∈ d.clusters, ∫ τ in BoxTrace.cube _ L, d.insertion C τ := by
  refine d.anomaly_of_clusters hp₀ hc hL d.insertion fun C h τ hτ => ?_
  exact (d.cluster_slices hp₀ hc (d.mem_clusters.mp h) τ hτ).congr'
    (eventually_nhdsWithin_of_forall fun _ ha => d.fixed_eq τ hτ ha)

/-- Let the times of the edges outside `C` be kept in `(c, L]`. For every proper set `C` with
connected induced graph the limit of the integral over the faces of the edges in `C` is the integral
of `insertion C`. If `τ(Γ[C]) ≠ 0`, both are zero. -/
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

/-- The sum of `trace_insertion` over all proper sets `C` with connected induced graph. -/
theorem traces_insertions (hc' : 0 < c) (hl : c < L) :
    d.traces L c = ∑ C ∈ d.connectedCuts, ∫ τ in window (d.G.edgeSet C) c L, d.insertion C τ :=
  Finset.sum_congr rfl fun _ ha => d.trace_insertion hp₀ hc hc' hl ha

/-- For a proper tight set `C` in `clusters`, let the times of the other edges be larger than the
scale `a` of the times of the edges in `C`. The limit `a → 0` of the integral over the faces is the
integral of `insertion C` over the times in `(0, L]`. -/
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

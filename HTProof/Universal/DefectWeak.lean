module

public import HTProof.Universal.DefectExterior
public import HTProof.Analysis.BoxFirstTrace

/-!
# The anomaly as a sum over the maximal sets of edges with `τ = 0`

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let a connected graph with an
edge and with a vertex on the defect be given, and let the defect be smaller than the bulk. The
anomaly of the graph at the scale `L` is the limit of the integral over the lower faces of the box
of its times. Besides the whole graph only the sets `S` of edges in `blocks` contribute to it. These
are the nonempty proper subsets which are edge sets of induced graphs with `τ = 0` and are maximal
with this property. For such a set `S`, consider the integral of the flux over the times at which
the edges in `S` have times at most `a`, one of them equal to `a`, while the times of the other
edges are in `(a,L]`. Its limit for `a → 0` exists (`residue_limit`) and is called the residue of
`S`.

* `first_trace`: the limit on a box on which the times of the other edges have positive lower
  bounds. It follows from Stokes' theorem, since the proper subsets of `S` do not contribute.
* `weak_cut`: the bounds are uniform in the other times, so these can be integrated down to `a`.
* `anomaly_residues`: the anomaly at the scale `L` is the contribution `collision` of the whole
  graph plus the sum of the residues of the sets in `blocks`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s) (hc : 0 < r+s)
  {S : Finset (Fin (d.m+1))} {L : ℝ} {x y : Times (d.m+1)}

/-- A proper subset of a set `Maximal` of edges is not `Maximal`. -/
theorem proper_subface (hs : d.Maximal S) {U : Finset (Fin (d.m+1))} (hu : U ⊂ S) :
    ¬d.Maximal U := by
  intro hh
  obtain ⟨C,ht,he⟩ := d.induced hs
  exact hu.2 (he.symm ▸ hh.2.2.2 C ht (hu.1.trans he.subset))

include hc

/-- Let the lower ends of a box of times be zero exactly for the edges in a set `S` of `blocks`.
Then the integral of the flux over the faces `t_e = a`, `e ∈ S`, on which the edges in `S` have
times at most `a`, converges for `a → 0`. The limit is the flux through the other faces of the box
minus the integral of the divergence. -/
theorem first_trace (hL : 0 < L) (hv : Valid L x y) (hs : zeros x ∈ d.blocks) :
    Tendsto (inner d.faces x y) (𝓝[>] 0)
      (𝓝 (defect d.faces d.divergence x y)) := by
  have hF := d.face_integrable hc (L := L)
  have hg := d.div_integrable hc hL
  have hsplit := defect_splits hF hg
  obtain ⟨hn,hm⟩ := d.mem_blocks.mp hs
  refine inner_of_defect hF hg hv hm.2.1 (hsplit.first hv ?_)
  intro a b hab hsub
  apply hsplit.vanish_below hab (d.interior_zero hc)
  intro u v huv hne hu
  have hlt := lt_of_le_of_lt hu hsub
  have hp : zeros u ≠ Finset.univ := fun h => hlt.2 (h.symm ▸ Finset.subset_univ _)
  exact tendsto_defect hF hg huv hne
    (d.inner_zero hc hL huv hp (d.proper_subface hm hlt))

/-- The flux near the face of a set `S` in `blocks`, with the other times larger than `a`, is
dominated by an integrable function of these times, and its integrals over boxes converge for
`a → 0`. -/
theorem weak_cut (hL : 0 < L) (hs : S ∈ d.blocks) : Weak L (cut d.faces L S) := by
  refine (d.uniform_slices hc (d.mem_blocks.mp hs).2 hL).weak hL ?_
  exact fun _ _ hv he => ⟨_,d.first_trace hc hL hv (he.symm ▸ hs)⟩

/-- Let the lower ends of a box of times be zero exactly for the edges in a set `S` of `blocks`. The
limit for `a → 0` of the integral of the flux near the face of `S`, over the times of the other
edges in this box, is the flux through the other faces minus the integral of the divergence. -/
theorem weak_cut_eq (hL : 0 < L) (hv : Valid L x y) (hs : zeros x ∈ d.blocks) :
    weakMass (zeros x) (cut d.faces L (zeros x)) x y = defect d.faces d.divergence x y := by
  have hh := (d.weak_cut hc hL hs).mass_limit hv
  have ht := (d.uniform_slices hc (d.mem_blocks.mp hs).2 hL).integral hL hv rfl
  simp only [mass,Finset.Subset.refl,↓reduceIte] at hh
  exact tendsto_nhds_unique (hh.congr' ht) (d.first_trace hc hL hv hs)

omit hc in
/-- The densities in the times of the edges outside `S` which are used in the sum over all sets `S`:
the constant `collision` for the set of all edges, the flux `cut` near the face of `S` for a set in
`blocks`, and zero otherwise. -/
def onFace (L : ℝ) (S : Finset (Fin (d.m+1))) : ℝ → Density S :=
  if S = Finset.univ then fun _ _ => d.collision else
    if S ∈ d.blocks then cut d.faces L S else fun _ _ => 0

/-- The densities `onFace` are dominated by an integrable function, and their integrals over boxes
converge for `a → 0`. -/
theorem onFace_weak (hL : 0 < L) (S : Finset (Fin (d.m+1))) : Weak L (d.onFace L S) := by
  unfold onFace
  split
  · exact weak_const _
  split
  · exact d.weak_cut hc hL (by assumption)
  · exact weak_const _

/-- Let `S` be the set of the edges for whose times a box begins at zero. If the intervals of these
times are shrunk to `(0,a]`, the flux through the faces of the box away from zero minus the integral
of the divergence converges for `a → 0`. The limit is that of the integrals of the densities
`onFace` of `S` over the other times in the box. -/
theorem box_limit (hL : 0 < L) (hv : Valid L x y) :
    Tendsto (fun a => defect d.faces d.divergence x (shrink x y a)) (𝓝[>] 0)
      (𝓝 (weakMass (zeros x) (d.onFace L (zeros x)) x y)) := by
  by_cases he : zeros x = Finset.univ
  · have hx : x = 0 := funext fun i => (mem_zeros i).mp (he ▸ Finset.mem_univ _)
    rw [he,hx,onFace,ite_eq_left rfl,weakMass_const,top_mass]
    refine (d.collapse hc).congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    dsimp only
    rw [show shrink 0 y a = fun _ => a from funext fun i => by simp [shrink]]
    exact (d.total_box ha).symm
  have hF := d.face_integrable hc (L := L)
  have hg := d.div_integrable hc hL
  rw [onFace,ite_eq_right he]
  by_cases hs : zeros x ∈ d.blocks
  · rw [ite_eq_left hs,d.weak_cut_eq hc hL hv hs]
    exact tendsto_defect hF hg hv (d.mem_blocks.mp hs).2.2.1 (d.first_trace hc hL hv hs)
  rw [ite_eq_right hs,weakMass_const,show mass (zeros x) (fun _ => 0) x y = 0 by simp [mass]]
  rcases (zeros x).eq_empty_or_nonempty with hx|hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.shrink] with r hr using (d.interior_zero hc x _ hr hx).symm
  exact tendsto_defect hF hg hv hx (d.inner_zero hc hL hv he
    (fun hm => hs (d.mem_blocks.mpr ⟨he,hm⟩)))

omit hc in
/-- The residue of the set `S` of edges at the scale `L`: the limit for `a → 0` of the integral of
the flux over the times at which the edges in `S` have times at most `a`, one of them equal to `a`,
and the other edges times in `(a,L]`. -/
def residue (S : Finset (Fin (d.m+1))) (L : ℝ) :=
  weakMass S (cut d.faces L S) 0 (fun _ => L)

/-- For a set `S` in `blocks` the limit which defines `residue` exists. -/
theorem residue_limit (hL : 0 < L) (hs : S ∈ d.blocks) :
    Tendsto (fun a => ∫ τ in window S a L, slicedInner d.faces S a τ)
      (𝓝[>] 0) (𝓝 (d.residue S L)) := by
  have hv : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  refine ((d.weak_cut hc hL hs).mass_limit hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hz : S ⊆ zeros (0 : Times (d.m+1)) := fun i _ => (mem_zeros i).mpr rfl
  have hsub : window S a L ⊆ BoxTrace.cube _ L := fun τ hτ i hi =>
    ⟨lt_trans (show 0 < a from ha) (hτ i hi).1,(hτ i hi).2⟩
  rw [mass,ite_eq_left hz,cut]
  change (∫ τ in BoxTrace.cube _ L, (window S a L).indicator (slicedInner d.faces S a) τ) = _
  have hm : MeasurableSet (window S a L) := measurableSet_region _ _
  rw [integral_indicator hm,Measure.restrict_restrict hm,Set.inter_eq_left.mpr hsub]

/-- **The anomaly at the scale `L`** is the contribution of the whole graph plus the sum of the
residues of the sets in `blocks`. -/
theorem anomaly_residues (hL : 0 < L) :
    d.anomaly L = d.collision + ∑ S ∈ d.blocks, d.residue S L := by
  have hF := defect_splits (d.face_integrable hc) (d.div_integrable hc hL)
  have hv : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  rw [← d.total_box hL,eq_of_weak (d.onFace_weak hc hL) hF
    (fun _ _ h => d.box_limit hc hL h) hv,← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
  rw [show d.onFace L Finset.univ = (fun _ _ => d.collision) by simp [onFace],
    weakMass_const,top_mass]
  congr 1
  conv_rhs => rw [blocks,Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne := (Finset.mem_erase.mp hS).1
  by_cases hs : d.Maximal S <;> simp [onFace,hne,mem_blocks,hs,residue,weakMass_const,mass]

end HTProof.Graph.Defect.Diagram
end

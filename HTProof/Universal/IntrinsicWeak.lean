module

public import HTProof.Universal.IntrinsicExterior
public import HTProof.Analysis.BoxFirstTrace

/-!
# The contributions of maximal tight sets of edges as limits

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The dimension and the
codimension of the defect are positive.

Let `S` be a proper set of edges in `blocks`: the edges between the vertices of a set `C` with
`τ(Γ[C]) = 0`, and maximal with this property. If the Schwinger times of the edges in `S` go to zero
with a common scale, the integrals over the faces of these edges converge. No limit at fixed times
of the other edges has to be known for this.

* `first_trace`: if the times of the other edges are in fixed intervals away from zero, the integral
  over the faces converges. A smaller set of edges is not maximal (`proper_subface`), and so it does
  not contribute.
* `weak_cut`: the densities in the times of the other edges, for times larger than the scale, have a
  common integrable bound, and their integrals over boxes converge (`BoxTrace.Weak`).
* `residue`, `residue_limit`: the limit of the integral over the times in `(a, L]` of the other
  edges, where `a` is the scale. This is the contribution of `S`.
* `anomaly_residues`: at the scale `L` the anomaly of the graph, the limit of its lower faces, is
  the contribution `collision` of the whole graph plus the sum of the contributions `residue` of the
  sets in `blocks`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical

variable {h t r s : ℕ} (d : Diagram h t r s) (hp₀ : 0 < h+t) (hc : 0 < r+s)
  {S : Finset (Fin (d.m+1))} {L : ℝ} {x y : Times (d.m+1)}

/-- A proper subset of a maximal set of edges is not maximal. -/
theorem proper_subface (hs : d.Maximal S) {U : Finset (Fin (d.m+1))} (hu : U ⊂ S) :
    ¬d.Maximal U := by
  intro hh
  obtain ⟨C,ht,he⟩ := d.induced hs
  exact hu.2 (he.symm ▸ hh.2.2.2 C ht (hu.1.trans he.subset))

include hp₀ hc

/-- Let the times of the edges in a set of `blocks` go to zero, and let the other times be in fixed
intervals away from zero. Then the integral over the faces converges. The limit is the flux through
the faces of the box minus the integral of the divergence. -/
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
    (d.inner_zero hp₀ hc hL huv hp (d.proper_subface hm hlt))

/-- The densities on the faces of the edges in `S`, as functions of the other times above the scale,
have a common integrable bound, and their integrals over boxes converge. -/
theorem weak_cut (hL : 0 < L) (hs : S ∈ d.blocks) : Weak L (cut d.faces L S) := by
  refine (d.uniform_slices hp₀ hc (d.mem_blocks.mp hs).2 hL).weak hL ?_
  exact fun _ _ hv he => ⟨_,d.first_trace hp₀ hc hL hv (he.symm ▸ hs)⟩

/-- The limit of these integrals over a box is the flux through its faces minus the integral of the
divergence. -/
theorem weak_cut_eq (hL : 0 < L) (hv : Valid L x y) (hs : zeros x ∈ d.blocks) :
    weakMass (zeros x) (cut d.faces L (zeros x)) x y = defect d.faces d.divergence x y := by
  have hh := (d.weak_cut hp₀ hc hL hs).mass_limit hv
  have ht := (d.uniform_slices hp₀ hc (d.mem_blocks.mp hs).2 hL).integral hL hv rfl
  simp only [mass,Finset.Subset.refl,↓reduceIte] at hh
  exact tendsto_nhds_unique (hh.congr' ht) (d.first_trace hp₀ hc hL hv hs)

omit hp₀ hc in
/-- A family of densities for every set `S` of edges, at the scale going to zero: the contribution
of the whole graph if `S` is the set of all edges, the densities of `weak_cut` for `S` in `blocks`,
and zero otherwise. -/
def onFace (L : ℝ) (S : Finset (Fin (d.m+1))) : ℝ → Density S :=
  if S = Finset.univ then fun _ _ => d.collision else
    if S ∈ d.blocks then cut d.faces L S else fun _ _ => 0

/-- All these densities have an integrable bound and converging integrals over boxes. -/
theorem onFace_weak (hL : 0 < L) (S : Finset (Fin (d.m+1))) : Weak L (d.onFace L S) := by
  unfold onFace
  split
  · exact weak_const _
  split
  · exact d.weak_cut hp₀ hc hL (by assumption)
  · exact weak_const _

/-- For every box, if its sides which touch zero shrink to zero, the flux through the faces minus
the integral of the divergence converges to the limit of the integrals of the densities `onFace`. -/
theorem box_limit (hL : 0 < L) (hv : Valid L x y) :
    Tendsto (fun a => defect d.faces d.divergence x (shrink x y a)) (𝓝[>] 0)
      (𝓝 (weakMass (zeros x) (d.onFace L (zeros x)) x y)) := by
  by_cases he : zeros x = Finset.univ
  · have hx : x = 0 := funext fun i => (mem_zeros i).mp (he ▸ Finset.mem_univ _)
    rw [he,hx,onFace,ite_eq_left rfl,weakMass_const,Defect.Diagram.top_mass]
    refine (d.collapse hc).congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    dsimp only
    rw [show shrink 0 y a = fun _ => a from funext fun i => by simp [shrink]]
    exact (d.total_box ha).symm
  have hF := d.face_integrable hc (L := L)
  have hg := d.div_integrable hc hL
  rw [onFace,ite_eq_right he]
  by_cases hs : zeros x ∈ d.blocks
  · rw [ite_eq_left hs,d.weak_cut_eq hp₀ hc hL hv hs]
    exact tendsto_defect hF hg hv (d.mem_blocks.mp hs).2.2.1 (d.first_trace hp₀ hc hL hv hs)
  rw [ite_eq_right hs,weakMass_const,show mass (zeros x) (fun _ => 0) x y = 0 by simp [mass]]
  rcases (zeros x).eq_empty_or_nonempty with hx|hx
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.shrink] with r hr using (d.interior_zero hc x _ hr hx).symm
  exact tendsto_defect hF hg hv hx (d.inner_zero hp₀ hc hL hv he
    (fun hm => hs (d.mem_blocks.mpr ⟨he,hm⟩)))

omit hp₀ hc in
/-- **The contribution of the set `S` of edges to the anomaly at the scale `L`**: the limit of the
integrals over the faces of the edges in `S`, where the times of the other edges are in `(0, L]` and
larger than the scale. -/
def residue (S : Finset (Fin (d.m+1))) (L : ℝ) :=
  weakMass S (cut d.faces L S) 0 (fun _ => L)

/-- For a set `S` in `blocks` the integral over the faces at the scale `a`, and over the times in
`(a, L]` of the other edges, converges to `residue` for `a → 0`. -/
theorem residue_limit (hL : 0 < L) (hs : S ∈ d.blocks) :
    Tendsto (fun a => ∫ τ in window S a L, slicedInner d.faces S a τ)
      (𝓝[>] 0) (𝓝 (d.residue S L)) := by
  have hv : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  refine ((d.weak_cut hp₀ hc hL hs).mass_limit hv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hz : S ⊆ zeros (0 : Times (d.m+1)) := fun i _ => (mem_zeros i).mpr rfl
  have hsub : window S a L ⊆ BoxTrace.cube _ L := fun τ hτ i hi =>
    ⟨lt_trans (show 0 < a from ha) (hτ i hi).1,(hτ i hi).2⟩
  rw [mass,ite_eq_left hz,cut]
  change (∫ τ in BoxTrace.cube _ L, (window S a L).indicator (slicedInner d.faces S a) τ) = _
  have hm : MeasurableSet (window S a L) := measurableSet_region _ _
  rw [integral_indicator hm,Measure.restrict_restrict hm,Set.inter_eq_left.mpr hsub]

/-- **The anomaly at the scale `L`** is the contribution of the whole graph plus the sum of the
contributions of the sets of edges in `blocks`. -/
theorem anomaly_residues (hL : 0 < L) :
    d.anomaly L = d.collision + ∑ S ∈ d.blocks, d.residue S L := by
  have hF := defect_splits (d.face_integrable hc) (d.div_integrable hc hL)
  have hv : Valid L (0 : Times (d.m+1)) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  rw [← d.total_box hL,eq_of_weak (d.onFace_weak hp₀ hc hL) hF
    (fun _ _ h => d.box_limit hp₀ hc hL h) hv,← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
  rw [show d.onFace L Finset.univ = (fun _ _ => d.collision) by simp [onFace],
    weakMass_const,Defect.Diagram.top_mass]
  congr 1
  conv_rhs => rw [blocks,Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne := (Finset.mem_erase.mp hS).1
  by_cases hs : d.Maximal S <;> simp [onFace,hne,mem_blocks,hs,residue,weakMass_const,mass]

end HTProof.Graph.Defect.Intrinsic.Diagram
end

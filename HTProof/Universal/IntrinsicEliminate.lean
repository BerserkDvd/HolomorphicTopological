module

public import HTProof.Analysis.BoxSlices
public import HTProof.Universal.IntrinsicCritical
public import HTProof.Universal.IntrinsicMove
public import HTProof.Universal.IntrinsicRay

/-!
# Only maximal sets of edges contribute to the anomaly

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `S` be a proper nonempty
subset of the edges of a graph with defect edges. Consider times at which the edges in `S` have
times of order `a`, while the other times are fixed. The flux, multiplied by the Jacobian of the
scaling, tends to zero for `a → 0`, unless `S` is the edge set of an induced graph with `τ = 0` and
is maximal with this property (`Maximal`, `ray_zero`). There are two cases.

* If `S` is not contained in an induced graph with `τ = 0`, the inequality `Rank` is strict for `S`
  (`strict_prefix`), which gives an additional power of `a`.
* If `S` is contained in an induced graph with `τ = 0` which has an edge outside `S`, the component
  of the flux for an edge in `S` is compared with the one for this edge, whose time does not tend to
  zero.

So the integral of the flux near the face of `S` tends to zero (`inner_zero`), and only the proper
maximal sets (`blocks`) contribute to the anomaly besides the whole graph (`anomaly_of_maximal`).
The defect has positive dimension and is smaller than the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n (m+1)}

/-- If the first `N` edges in the order `σ`, `M` of them bulk edges, are not contained in an induced
graph with `τ = 0`, the inequality `Rank` is strict for them. -/
theorem strict_prefix {E : Finset (Fin (m+1))} (hv : Sparse D G E h t r s) (ht : 0 < h+t)
    (heq : E = G.edgeSet D) (σ : Equiv.Perm (Fin (m+1))) {N M : ℕ} (hn : N ≤ m+1)
    (hM : M ≤ (G.edgeSet D)ᶜ.card)
    (hf : Prefix (clocks D G) σ (order (clocks D G) σ) N M)
    (S : Finset (Fin (m+1))) (hs : S.Nonempty) (hp : ∀ i, σ i ∈ S ↔ i.val < N)
    (hx : ¬ Covered D G E h t r s S) :
    (h+t)*N + (r+s)*M + 2 ≤ (h+t)*rk (G.lift.permEdges σ) N +
      (r+s)*rk ((G.contract D).permEdges (order (clocks D G) σ)) M + N := by
  subst E
  have he : S = (headSet (m+1) N).map σ.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp [hp,headSet]
  have hcard : S.card = N := by
    rw [he,Finset.card_map]
    simp [headSet,Fin.card_filter_val_lt,min_eq_right hn]
  by_contra! h
  exact hx (covered_of_rank hv ht σ _ hf hM S hs hp (by rw [hcard]; exact h))

namespace Diagram
variable (d : Diagram h t r s) (hp₀ : 0 < h+t) (hc : 0 < r+s)
  {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)} {L : ℝ} {x y : Times (d.m+1)}

/-- The set `S` of edges is not empty, it is the edge set of an induced graph with `τ = 0`, and it
is not contained in a larger set of this kind. The product of the propagators of the graph does not
vanish identically. -/
def Maximal (S : Finset (Fin (d.m+1))) : Prop :=
  d.Survives ∧ S.Nonempty ∧ Covered d.D d.G d.E h t r s S ∧
  ∀ C, tau d.D d.G d.E C h t r s = 0 → S ⊆ (d.G.edgeList C).toFinset →
    (d.G.edgeList C).toFinset ⊆ S

/-- A maximal set of edges is the edge set of an induced graph with `τ = 0`. -/
theorem induced (hs : d.Maximal S) :
    ∃ C, tau d.D d.G d.E C h t r s = 0 ∧ S = (d.G.edgeList C).toFinset := by
  obtain ⟨C,ht,he⟩ := hs.2.2.1
  exact ⟨C,ht,he.antisymm (hs.2.2.2 C ht he)⟩

private theorem choose_mark (hv : d.Survives)
    (he : e ∈ S) (hx : ¬d.Maximal S) :
    ∃ f, ((f = e ∧ ¬Covered d.D d.G d.E h t r s S) ∨ f ∉ S) ∧
      ∀ u : Times (d.m+1), (∀ i, 0 < u i) →
        ‖d.vector f u‖ * (∏ i ∈ Finset.univ.erase f, u i) =
          ‖d.vector e u‖ * (∏ i ∈ Finset.univ.erase e, u i) := by
  by_cases hcov : Covered d.D d.G d.E h t r s S
  · have hbad : ¬∀ C, tau d.D d.G d.E C h t r s = 0 → S ⊆ (d.G.edgeList C).toFinset →
        (d.G.edgeList C).toFinset ⊆ S := fun hm => hx ⟨hv,⟨e,he⟩,hcov,hm⟩
    push Not at hbad
    obtain ⟨C,ht,hs,hf⟩ := hbad
    obtain ⟨f,hf,hout⟩ := Finset.not_subset.mp hf
    exact ⟨f,.inr hout,fun _ hp => d.tight_norm ht (List.mem_toFinset.mp hf)
      (List.mem_toFinset.mp (hs he)) hp⟩
  · exact ⟨e,.inl ⟨rfl,hcov⟩,fun _ _ => rfl⟩

/-- The flux is zero if the product of the propagators vanishes identically. -/
theorem vector_zero (hv : ¬d.Survives) (e : Fin (d.m+1))
    {u : Times (d.m+1)} (hu : ∀ i, 0 < u i) : d.vector e u = 0 := by
  have hz (z : JointSpace d.n d.Dᶜ.card h t r s) :
      product d.D d.G d.E h t r s 0 (ambient d.D (z,u)) = 0 :=
    by_contra fun hn => hv ⟨_,on_ambient d.D (z,u),hu,0,hn⟩
  rw [d.vector_eq e hu]
  simp only [integratePos,Intrinsic.density,hz,mul_zero,map_zero,integral_zero]

/-- If the product of the propagators does not vanish identically, the defect edges are all edges
between vertices on the defect. -/
theorem species (hc : 0 < r+s) (hs : d.Survives) : d.E = d.G.edgeSet d.D := by
  obtain ⟨_,hq,hp,z,hn⟩ := hs
  exact selection d.D d.G hq hp hc z d.allowed hn

include hp₀ hc

/-- **The flux tends to zero** if the times of the edges in a proper subset, which is not maximal,
tend to zero at fixed ratios. The subset is the set of the edges for which the lower end `x` of the
box is zero. -/
theorem ray_zero (hL : 0 < L) (hv : Valid L x y)
    (he : e ∈ zeros x) (hproper : zeros x ≠ Finset.univ) (hx : ¬d.Maximal (zeros x))
    {u : Times d.m} (hu : u ∈ ratios x y e) :
    Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 0) := by
  by_cases hs : d.Survives
  case neg =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hL] with a ha
    have h := fun i => (rescale_mem hv ha.1 ha.2 hu i (Set.mem_univ _)).1
    rw [ray,d.faces_eq e ha.1 h,d.vector_zero hs e (insertNth_pos e ha.1 h),smul_zero]
  obtain ⟨f,hf,hmark⟩ := d.choose_mark hs he hx
  obtain ⟨η,hη,_,hηx⟩ := hv.exists_floor
  obtain ⟨C,_,hb⟩ := d.interior_bound hc hL f
  have hprod : 0 < ∏ j, u j := Finset.prod_pos fun i _ =>
    (ratios_subset hv e hu i (Set.mem_univ _)).1
  have hsq : Tendsto (fun a : ℝ => C * Real.sqrt a / ((∏ j, u j) * Real.sqrt η))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).const_mul C).div_const
      ((∏ j, u j) * Real.sqrt η)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Ioc_mem_nhdsGT hL,Ioo_mem_nhdsGT hη] with a ha ha'
  let v := rescale (x ∘ e.succAbove) a u
  let z := Fin.insertNth (α := fun _ => ℝ) e a v
  have hv' : v ∈ BoxTrace.cube (Fin d.m) L := rescale_mem hv ha.1 ha.2 hu
  have ht : ∀ i, 0 < z i := insertNth_pos e ha.1 fun i => (hv' i (Set.mem_univ _)).1
  obtain ⟨σ,j,hm,hj,hlow,hp⟩ := sort_ray he hproper hηx ha.1 ha'.2 hu
  have htop : ∀ i, z i ≤ L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [z,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨ha.2,fun i => (hv' i (Set.mem_univ _)).2⟩
  obtain ⟨l,hl,hgap⟩ : ∃ l, η ≤ z (σ l) ∧ FaceGap false d.D d.G h t r s f σ l := by
    rcases hf with ⟨rfl,hnc⟩|hout
    · refine ⟨j,hlow,fun N M hM hf' h1 h2 => ?_⟩
      simp only [Bool.false_eq_true,↓reduceIte] at h2
      have hn : N = j.val := by omega
      subst N
      exact strict_prefix (d.sparse_of_survives hs) hp₀ (d.species hc hs) σ j.isLt.le hM hf' _ ⟨_,he⟩ hp hnc
    · have hle : j ≤ σ.symm f := by
        apply le_of_not_gt
        intro hlt
        have h := (hp (σ.symm f)).mpr hlt
        rw [σ.apply_symm_apply] at h
        exact hout h
      exact ⟨σ.symm f,hlow.trans (hm hle),fun _ _ _ _ h1 h2 => False.elim (by simp at h2; omega)⟩
  have h := hb z ht htop σ hm l hgap e
  rw [hmark z ht] at h
  rw [le_div_iff₀ (mul_pos hprod (Real.sqrt_pos.mpr hη)),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl)
    (mul_nonneg (norm_nonneg _) hprod.le)) ?_
  rw [norm_ray_prod _ _ _ ha.1,d.faces_eq e ha.1 (fun i => (hv' i (Set.mem_univ _)).1)]
  simpa only [z,v,prod_erase_insertNth,Fin.insertNth_apply_same] using h

/-- The integral of the flux near the face of a proper subset which is not maximal tends to zero. -/
theorem inner_zero (hL : 0 < L) (hv : Valid L x y)
    (hproper : zeros x ≠ Finset.univ) (hx : ¬d.Maximal (zeros x)) :
    Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 0) := by
  simpa using d.inner_of_ray hc hL hv (fun _ _ => 0)
    (fun _ he _ hu => d.ray_zero hp₀ hc hL hv he hproper hx hu)

omit hp₀ hc in
/-- The proper subsets of the edges which are maximal among the edge sets of induced graphs with
`τ = 0`. -/
def blocks := (Finset.univ.erase Finset.univ).filter d.Maximal

omit hp₀ hc in
/-- The elements of `blocks` are the proper subsets with the property `Maximal`. -/
theorem mem_blocks : S ∈ d.blocks ↔ S ≠ Finset.univ ∧ d.Maximal S := by simp [blocks]

/-- **The anomaly from the maximal sets of edges.** If for every `S` in `blocks` the flux near the
face of `S` converges to the integral of an integrable function `f S` of the other times, the
anomaly is the contribution of the whole graph plus the sum of the integrals of the `f S`. -/
theorem anomaly_of_maximal (hL : 0 < L)
    (f : ∀ S : Finset (Fin (d.m+1)), Density S)
    (hf : ∀ S ∈ d.blocks, IntegrableOn (f S) (BoxTrace.cube _ L))
    (htrace : ∀ x y, Valid L x y → zeros x ∈ d.blocks →
      Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 (mass (zeros x) (f (zeros x)) x y))) :
    d.anomaly L = d.collision +
      ∑ S ∈ d.blocks, ∫ u in BoxTrace.cube (↥(Sᶜ)) L, f S u := by
  let g : ∀ S : Finset (Fin (d.m+1)), Density S := fun S => if S ∈ d.blocks then f S else 0
  have hg (S) : IntegrableOn (g S) (BoxTrace.cube _ L) := by
    unfold g
    split
    · exact hf S (by assumption)
    · exact integrableOn_zero
  have hg0 : g ∅ = 0 := by
    have h : ∅ ∉ d.blocks := fun h => Finset.not_nonempty_empty (d.mem_blocks.mp h).2.2.1
    simp [g,h]
  have ht : ∀ x y, Valid L x y → (zeros x).Nonempty → zeros x ≠ Finset.univ →
      Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 (mass (zeros x) (g (zeros x)) x y)) := by
    intro x y hv _ hne
    by_cases h : zeros x ∈ d.blocks
    · simpa only [g,ite_eq_left h] using htrace x y hv h
    · have hn : ¬d.Maximal (zeros x) := fun hh => h (d.mem_blocks.mpr ⟨hne,hh⟩)
      simpa [g,h,mass] using d.inner_zero hp₀ hc hL hv hne hn
  rw [d.anomaly_of_traces hc hL g hg hg0 ht]
  congr 1
  conv_rhs => rw [blocks,Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne := (Finset.mem_erase.mp hS).1
  by_cases h : d.Maximal S <;> simp [g,mem_blocks,h,hne]

/-- If `blocks` is empty, the anomaly is the contribution of the whole graph. -/
theorem anomaly_no_blocks (hL : 0 < L) (hb : d.blocks = ∅) : d.anomaly L = d.collision := by
  simpa [hb] using d.anomaly_of_maximal hp₀ hc hL (fun _ => 0) (by simp [hb]) (by simp [hb])

end Diagram
end HTProof.Graph.Defect.Intrinsic
end

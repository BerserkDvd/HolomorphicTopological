module

public import HTProof.Analysis.BoxSlices
public import HTProof.Universal.DefectCritical
public import HTProof.Universal.DefectMove

/-!
# Only maximal tight subgraphs contribute to the anomaly

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let the times of a proper
nonempty set `S` of edges tend to zero together, with fixed ratios, while the other times are fixed.
The integral over the corresponding part of the lower faces tends to zero, unless `S` is the set of
all edges of `Γ[C]` for a set `C` of vertices with `τ(Γ[C]) = 0`, and `S` is maximal with this
property (`Diagram.Maximal`, `Diagram.inner_zero`). Such a set is called a *maximal tight set* of
edges. The reasons are the following. If `S` is not contained in such a `Γ[C]`, the inequality for
the ranks of the edges is strict (`strict_prefix`), and the integrand is small. If `S` is a proper
part of the edges of such a `Γ[C]`, the differential `dt_e` of the face can be moved to an edge of
`Γ[C]` outside `S` (`DefectMove.lean`).

So the anomaly at the scale `L` is its limit for small scales plus the contributions of the proper
maximal sets, `Diagram.blocks` (`Diagram.anomaly_of_maximal`). For a tight graph there are no such
sets, and the anomaly does not depend on the scale (`Diagram.anomaly_tight`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n (m+1)}

/-- Let the restricted product of the propagators not vanish identically. The inequality for the
ranks of the first `N` edges in the order `σ` is strict, if these edges do not all belong to `Γ[C]`
for a set `C` of vertices with `τ(Γ[C]) = 0`. -/
theorem strict_prefix (hv : Survives D G h t r s) (hc : 0 < r+s)
    (ho : Off D G) (σ : Equiv.Perm (Fin (m+1))) (N : ℕ) (hn : N ≤ m+1)
    (S : Finset (Fin (m+1))) (hs : S.Nonempty) (hp : ∀ i, σ i ∈ S ↔ i.val < N)
    (hx : ¬ Covered D G h t r s S) :
    (h+t+(r+s))*N + 2 ≤ (h+t)*rk (G.lift.permEdges σ) N +
      (r+s)*rk ((pinned D G ho).permEdges σ) N + N := by
  have he : S = (headSet (m+1) N).map σ.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp [hp,headSet]
  have hcard : S.card = N := by
    rw [he,Finset.card_map]
    simp [headSet,Fin.card_filter_val_lt,min_eq_right hn]
  by_contra! h
  exact hx (covered_of_rank hv hc ho σ N S hs hp (by rw [hcard]; exact h))

namespace Diagram
variable (d : Diagram h t r s) (hc : 0 < r+s)
  {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)} {L : ℝ} {x y : Times (d.m+1)}

/-- The set `S` is not empty, it is the set of the edges of `Γ[C]` for a set `C` of vertices with
`τ(Γ[C]) = 0`, and it is not a proper part of another such set of edges. Moreover the restricted
product of the propagators is not identically zero. -/
def Maximal (S : Finset (Fin (d.m+1))) : Prop :=
  Survives d.D d.G h t r s ∧ S.Nonempty ∧ Covered d.D d.G h t r s S ∧
  ∀ C, tau d.D d.G C h t r s = 0 → S ⊆ (d.G.edgeList C).toFinset →
    (d.G.edgeList C).toFinset ⊆ S

/-- A maximal set of edges is the set of edges of `Γ[C]` for a set `C` of vertices with
`τ(Γ[C]) = 0`. -/
theorem induced (hs : d.Maximal S) :
    ∃ C, tau d.D d.G C h t r s = 0 ∧ S = (d.G.edgeList C).toFinset := by
  obtain ⟨C,ht,he⟩ := hs.2.2.1
  exact ⟨C,ht,he.antisymm (hs.2.2.2 C ht he)⟩

/-- Let `S` be a set of edges which is not maximal, and `e` an edge in `S`. Let the restricted
product of the propagators not vanish identically. Then there is an edge `f` with the same absolute
value of the flux times the product of the other times, such that `f` is not in `S`, or `f = e` and
the edges in `S` do not all belong to one `Γ[C]` with `τ(Γ[C]) = 0`. -/
private theorem choose_mark (hv : Survives d.D d.G h t r s)
    (he : e ∈ S) (hx : ¬d.Maximal S) :
    ∃ f, ((f = e ∧ ¬Covered d.D d.G h t r s S) ∨ f ∉ S) ∧
      ∀ u : Times (d.m+1), (∀ i, 0 < u i) →
        ‖d.vector f u‖ * (∏ i ∈ Finset.univ.erase f, u i) =
          ‖d.vector e u‖ * (∏ i ∈ Finset.univ.erase e, u i) := by
  by_cases hcov : Covered d.D d.G h t r s S
  · have hbad : ¬∀ C, tau d.D d.G C h t r s = 0 → S ⊆ (d.G.edgeList C).toFinset →
        (d.G.edgeList C).toFinset ⊆ S := fun hm => hx ⟨hv,⟨e,he⟩,hcov,hm⟩
    push Not at hbad
    obtain ⟨C,ht,hs,hf⟩ := hbad
    obtain ⟨f,hf,hout⟩ := Finset.not_subset.mp hf
    exact ⟨f,.inr hout,fun _ hp => d.tight_norm ht (List.mem_toFinset.mp hf)
      (List.mem_toFinset.mp (hs he)) hp⟩
  · exact ⟨e,.inl ⟨rfl,hcov⟩,fun _ _ => rfl⟩

/-- The flux is zero if the restricted product of the propagators is identically zero. -/
theorem vector_zero (hv : ¬Survives d.D d.G h t r s) (e : Fin (d.m+1))
    {u : Times (d.m+1)} (hu : ∀ i, 0 < u i) : d.vector e u = 0 := by
  have hz (z : JointSpace d.n d.Dᶜ.card h t r s) :
      product d.D d.G h t r s 0 (ambient d.D (z,u)) = 0 :=
    by_contra fun hn => hv ⟨_,on_ambient d.D (z,u),hu,0,hn⟩
  rw [d.vector_eq e hu]
  simp only [integratePos,componentDensity,hz,mul_zero,map_zero,integral_zero]

include hc

/-- Let the times of a nonempty proper set of edges, the set `zeros x`, tend to zero with fixed
ratios. The integrand on the lower face, multiplied by the Jacobian, tends to zero if this set is
not maximal. -/
theorem ray_zero (hL : 0 < L) (hv : Valid L x y)
    (he : e ∈ zeros x) (hproper : zeros x ≠ Finset.univ) (hx : ¬d.Maximal (zeros x))
    {u : Times d.m} (hu : u ∈ ratios x y e) :
    Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 0) := by
  by_cases hs : Survives d.D d.G h t r s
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
    · refine ⟨j,hlow,fun ho N h1 h2 => ?_⟩
      simp only [Bool.false_eq_true,↓reduceIte] at h2
      have hn : N = j.val := by omega
      subst N
      exact strict_prefix hs hc ho σ _ j.isLt.le _ ⟨_,he⟩ hp hnc
    · have hle : j ≤ σ.symm f := by
        apply le_of_not_gt
        intro hlt
        have h := (hp (σ.symm f)).mpr hlt
        rw [σ.apply_symm_apply] at h
        exact hout h
      exact ⟨σ.symm f,hlow.trans (hm hle),fun _ _ h1 h2 => False.elim (by simp at h2; omega)⟩
  have h := hb z ht htop σ hm l hgap e
  rw [hmark z ht] at h
  rw [le_div_iff₀ (mul_pos hprod (Real.sqrt_pos.mpr hη)),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl)
    (mul_nonneg (norm_nonneg _) hprod.le)) ?_
  rw [norm_ray_prod _ _ _ ha.1,d.faces_eq e ha.1 (fun i => (hv' i (Set.mem_univ _)).1)]
  simpa only [z,v,prod_erase_insertNth,Fin.insertNth_apply_same] using h

/-- **The integrals over the lower faces tend to zero** when the times of a proper set of edges tend
to zero together which is not maximal. -/
theorem inner_zero (hL : 0 < L) (hv : Valid L x y)
    (hproper : zeros x ≠ Finset.univ) (hx : ¬d.Maximal (zeros x)) :
    Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 0) := by
  simpa using d.inner_of_ray hc hL hv (fun _ _ => 0)
    (fun _ he _ hu => d.ray_zero hc hL hv he hproper hx hu)

omit hc in
/-- The proper sets of edges which are maximal. -/
def blocks := (Finset.univ.erase Finset.univ).filter d.Maximal

omit hc in
/-- A set of edges is in `blocks` if and only if it is proper and maximal. -/
theorem mem_blocks : S ∈ d.blocks ↔ S ≠ Finset.univ ∧ d.Maximal S := by simp [blocks]

/-- **The anomaly as a sum over the maximal sets of edges.** If for every `S` in `blocks` the
integrals over the lower faces tend to an integral of an integrable function `f S`, then the anomaly
is `collision` plus the sum of the integrals of these functions. -/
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
      simpa [g,h,mass] using d.inner_zero hc hL hv hne hn
  rw [d.anomaly_of_traces hc hL g hg hg0 ht]
  congr 1
  conv_rhs => rw [blocks,Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne := (Finset.mem_erase.mp hS).1
  by_cases h : d.Maximal S <;> simp [g,mem_blocks,h,hne]

/-- If there are no proper maximal sets of edges, the anomaly is equal to its limit for small
scales. -/
theorem anomaly_no_blocks (hL : 0 < L) (hb : d.blocks = ∅) : d.anomaly L = d.collision := by
  simpa [hb] using d.anomaly_of_maximal hc hL (fun _ => 0) (by simp [hb]) (by simp [hb])

/-- **The anomaly of a tight graph does not depend on the scale.** -/
theorem anomaly_tight (hL : 0 < L) (ht : d.Tight) : d.anomaly L = d.collision := by
  apply d.anomaly_no_blocks hc hL
  refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
  obtain ⟨hne,hs⟩ := d.mem_blocks.mp hS
  have hfull : (d.G.edgeList Finset.univ).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by simp [Graph.mem_edgeList]
  exact hne ((Finset.subset_univ S).antisymm (by
    simpa [hfull] using hs.2.2.2 Finset.univ ht.1 (by simp [hfull])))

end Diagram
end HTProof.Graph.Defect
end

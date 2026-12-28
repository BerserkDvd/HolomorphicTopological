module

public import HTProof.Universal.IntrinsicEliminate
public import HTProof.Universal.GraphExteriorBound
public import HTProof.Analysis.BoxWindow

/-!
# Integration up to exterior collisions with intrinsic edges

Section 7, U8(d). Above a maximal cluster every larger prefix is
strict. This supplies an integrable bound uniform as exterior times
approach zero. Only the fixed positive exterior calculation is needed
to determine the contribution of such a cluster.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic.Diagram
open MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (hp₀ : 0 < h+t) (hc : 0 < r+s)
  {S : Finset (Fin (d.m+1))} {L : ℝ} {x y : Times (d.m+1)}

def SliceLimit (S : Finset (Fin (d.m+1))) (f : Density S) : Prop :=
  ∀ τ : ↥(Sᶜ) → ℝ, (∀ i, 0 < τ i) →
    Tendsto (fun a => slicedInner d.faces S a τ) (𝓝[>] 0) (𝓝 (f τ))

include hp₀ hc

theorem tail_gap (hs : d.Maximal S) (e : Fin (d.m+1))
    (σ : Equiv.Perm (Fin (d.m+1))) (j : Fin (d.m+1))
    (hj : σ j ∉ S) (hp : ∀ i, σ i ∈ S → i < j) :
    FaceGap true d.D d.G h t r s e σ j := by
  intro N M hM hf _ hjN
  obtain ⟨hjN,hn⟩ : j.val < N ∧ N ≤ d.m+1 := hjN
  let P := Finset.univ.filter fun i => (σ.symm i).val < N
  have he (i) : σ i ∈ P ↔ i.val < N := by simp [P]
  have hj' := (he j).mpr hjN
  refine strict_prefix (d.sparse_of_survives hs.1) hp₀ (d.species hc hs.1) σ hn hM hf P ⟨_,hj'⟩ he ?_
  rintro ⟨C,ht,hP⟩
  refine hj (hs.2.2.2 C ht (fun i hi => hP ?_) (hP hj'))
  obtain ⟨l,rfl⟩ := σ.surjective i
  exact (he _).mpr (lt_trans (show l.val < j.val from hp l hi) hjN)

theorem exterior_bound (hs : d.Maximal S) (hL : 0 < L) (e : Fin (d.m+1)) :
    ExteriorBound d.faces S L e := by
  obtain ⟨C,hC,hb⟩ := d.sector_bound hc true hL e
  refine ⟨C,hC,fun a ha hle u hu i hi hsep => ?_⟩
  let v := Fin.insertNth (α := fun _ => ℝ) e a u
  have ht : ∀ j, v j ≤ L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [v,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨hle,fun j => (hu j (Set.mem_univ _)).2⟩
  let σ := Tuple.sort v
  have hm : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have hp := fun j => (hu j (Set.mem_univ _)).1
  have hg := d.tail_gap hp₀ hc hs e σ (σ.symm i) (by simpa using hi)
    (fun l hl => hm.reflect_lt (by simpa [v] using hsep (σ l) hl))
  have h := hb v (insertNth_pos e ha hp) ht σ hm (σ.symm i) hg i
  rw [d.faces_eq e ha hp]
  simpa only [v,prod_erase_insertNth,weightFactor,↓reduceIte,mul_one,σ.apply_symm_apply] using h

theorem uniform_slices (hs : d.Maximal S) (hL : 0 < L) : UniformSlices d.faces L S := by
  intro e
  obtain ⟨B,hi,hb⟩ := BoxTrace.maximal_ray_bound d.faces hL e (d.marked_bound hc hL)
    (d.exterior_bound hp₀ hc hs hL e.val)
  refine ⟨B,hi,fun x y hv hx a ha hle hlow => ⟨?_,hb x y hv hx a ha hle hlow⟩⟩
  have hm : MeasurableSet (ratios x y e.val) := measurableSet_region _ _
  refine (hi.mono_set (ratios_subset hv e.val)).mono'
    (ContinuousOn.aestronglyMeasurable ?_ hm)
    ((ae_restrict_iff' hm).mpr (.of_forall (hb x y hv hx a ha hle hlow)))
  exact ((d.faces_continuous e.val a ha hle).comp
    (continuous_rescale (x ∘ e.val.succAbove) a).continuousOn
    (fun _ hu => rescale_mem hv ha hle hu)).const_smul (∏ i, BoxTrace.factor (x ∘ e.val.succAbove) a i)

theorem slice_integrable (hs : d.Maximal S) (hL : 0 < L) {f : Density S}
    (hf : d.SliceLimit S f) : IntegrableOn f (BoxTrace.cube _ L) := by
  exact integrableOn_of_slices d.faces hL (d.uniform_slices hp₀ hc hs hL) _
    (fun τ hτ => hf τ (fun i => (hτ i (Set.mem_univ _)).1))

omit hp₀ in
theorem inner_of_slices (hL : 0 < L) (hv : Valid L x y) (hx : zeros x = S)
    {f : Density S} (hf : d.SliceLimit S f) :
    Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 (mass S f x y)) := by
  refine tendsto_inner_of_slices _ hL hx ?_ _ (fun τ hτ =>
    hf τ fun i => (hv _).1.trans_lt (hτ i (Set.mem_univ _)).1)
  intro e
  obtain ⟨B,hi,hb⟩ := BoxTrace.ray_bound _ (d.marked_bound hc hL) hL hv e.val
  refine ⟨B,hi,fun a ha hle => ⟨?_,hb a ha hle⟩⟩
  have hm : MeasurableSet (ratios x y e.val) := measurableSet_region _ _
  refine hi.mono' (ContinuousOn.aestronglyMeasurable ?_ hm)
    ((ae_restrict_iff' hm).mpr (.of_forall (hb a ha hle)))
  exact ((d.faces_continuous e.val a ha hle).comp
    (continuous_rescale (x ∘ e.val.succAbove) a).continuousOn
    (fun _ hu => rescale_mem hv ha hle hu)).const_smul (∏ i, BoxTrace.factor (x ∘ e.val.succAbove) a i)

theorem anomaly_of_slices (hL : 0 < L)
    (f : ∀ S : Finset (Fin (d.m+1)), Density S)
    (hf : ∀ S ∈ d.blocks, d.SliceLimit S (f S)) :
    d.anomaly L = d.collision +
      ∑ S ∈ d.blocks, ∫ u in BoxTrace.cube (↥(Sᶜ)) L, f S u :=
  d.anomaly_of_maximal hp₀ hc hL f
    (fun S hs => d.slice_integrable hp₀ hc (d.mem_blocks.mp hs).2 hL (hf S hs))
    (fun _ _ hv hs => d.inner_of_slices hc hL hv rfl (hf _ hs))

end HTProof.Graph.Defect.Intrinsic.Diagram
end

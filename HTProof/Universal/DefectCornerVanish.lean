module

public import HTProof.Universal.DefectCornerRay
public import HTProof.Universal.DefectCornerBoxes

/-!
# The lower faces which contribute on an upper face

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The fluxes on the face `{t_ω = L}`
of a `Corner` are written as functions of all times which do not depend on `t_ω`. If `ω` belongs to
the edges whose times tend to zero, then the flux on the lower face, multiplied by the Jacobian,
tends to zero (`ray_upper`). The reason is that the Jacobian contains a factor for the time `t_ω`,
although the flux does not depend on this time. In particular the term of the whole graph is zero.

Together with `DefectCornerRay.lean`, only those lower faces contribute for which the edges whose
times tend to zero are a maximal tight set (`Diagram.Maximal`) without `ω` (`inner_zero`). For these
it is enough to know the limits at fixed times of the other edges (`SliceLimit`, `inner_of_slices`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) (hc : 0 < r+s)
  {x y : Times (d.m+1)} {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}


include hc

/-- **The flux on the lower face tends to zero** if `ω` belongs to the edges whose times tend to
zero. -/
theorem ray_upper (hv : Valid d.L x y) (hi : d.ω ∈ zeros x)
    {u : Times d.m} (hu : u ∈ ratios x y e) :
    Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 0) := by
  by_cases he : e = d.ω
  · subst e
    simp [ray,faces,frozen,comp_def,d.vector_self]
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm he)
  obtain ⟨C,hC,hb⟩ := d.interior_bound hc d.pos e
  have hprod : 0 < ∏ j, u j := Finset.prod_pos fun i _ =>
    (ratios_subset hv e hu i (Set.mem_univ _)).1
  have hsq : Tendsto (fun a : ℝ => C * (a * u l) / ((∏ j, u j) * d.L))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (u l)).const_mul C
      |>.div_const ((∏ j, u j) * d.L))
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Ioc_mem_nhdsGT d.pos] with a ha
  let v := rescale (x ∘ e.succAbove) a u
  let z := Fin.insertNth (α := fun _ => ℝ) e a v
  have hv' : v ∈ BoxTrace.cube (Fin d.m) d.L := rescale_mem hv ha.1 ha.2 hu
  have hp : ∀ i, 0 < z i := insertNth_pos e ha.1 fun i => (hv' i (Set.mem_univ _)).1
  have ht : ∀ i, z i ≤ d.L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [z,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨ha.2,fun i => (hv' i (Set.mem_univ _)).2⟩
  let σ := Tuple.sort (d.freeze z)
  have h := hb _ (d.freeze_pos hp) (d.freeze_le ht) σ (Tuple.monotone_sort _) (σ.symm e)
    (fun _ _ h1 h2 => False.elim (by simp at h2; omega)) e
  rw [σ.apply_symm_apply] at h
  have h' := le_of_mul_le_mul_right h (Real.sqrt_pos.mpr (d.freeze_pos hp e))
  have hz : z d.ω = a * u l := by
    rw [← hl,show z (e.succAbove l) = v l from Fin.insertNth_apply_succAbove _ _ _ _]
    simp [v,rescale,BoxTrace.factor,hl,(mem_zeros _).mp hi]
  have hh := mul_le_mul_of_nonneg_right h' (hp d.ω).le
  rw [mul_assoc,← d.freeze_prod he,hz,← mul_assoc] at hh
  rw [le_div_iff₀ (mul_pos hprod d.pos),← mul_assoc,norm_ray_prod _ _ _ ha.1]
  simpa only [z,v,prod_erase_insertNth] using! hh

/-- Limits at fixed ratios of the times give limits of the integrals over the lower faces. -/
theorem inner_of_ray (hv : Valid d.L x y)
    (p : Fin (d.m+1) → Times d.m → ℂ)
    (hp : ∀ e ∈ zeros x, ∀ u ∈ ratios x y e,
      Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 (p e u))) :
    Tendsto (inner d.faces x y) (𝓝[>] 0)
      (𝓝 (∑ e ∈ zeros x, ∫ u in ratios x y e, p e u)) :=
  BoxTrace.tendsto_inner_of_ray _ (d.marked_bound hc) d.faces_continuous d.pos hv p hp

/-- **The integrals over the lower faces tend to zero**, if `ω` belongs to the edges whose times
tend to zero, or if these edges are not a maximal set. -/
theorem inner_zero (hv : Valid d.L x y) (hx : d.ω ∈ zeros x ∨ ¬d.Maximal (zeros x)) :
    Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 0) := by
  have hh (e) (he : e ∈ zeros x) (u) (hu : u ∈ ratios x y e) :
      Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 0) := by
    by_cases hi : d.ω ∈ zeros x
    · exact d.ray_upper hc hv hi hu
    · exact d.ray_zero hc hv hi he (fun h => hi (h ▸ Finset.mem_univ _)) (hx.resolve_left hi) hu
  simpa using d.inner_of_ray hc hv (fun _ _ => 0) hh

omit hc in
/-- For all fixed positive times `τ` of the edges outside `S`, the sum over the edges `e` in `S` of
the integrals over the face `{t_e = a}`, with the other times of `S` in `(0, a]`, tends to `f τ` as
`a → 0`. This is the condition `Diagram.SliceLimit` for the fluxes on the face `{t_ω = L}`. -/
def SliceLimit (S : Finset (Fin (d.m+1))) (f : Density S) : Prop :=
  ∀ τ : ↥(Sᶜ) → ℝ, (∀ i, 0 < τ i) →
    Tendsto (fun a => slicedInner d.faces S a τ) (𝓝[>] 0) (𝓝 (f τ))

/-- The integrals over the lower faces of a box tend to the integral of the limit at fixed times of
the other edges. -/
theorem inner_of_slices (hv : Valid d.L x y) (hx : zeros x = S)
    {f : Density S} (hf : d.SliceLimit S f) :
    Tendsto (inner d.faces x y) (𝓝[>] 0) (𝓝 (mass S f x y)) := by
  have hL := d.pos
  refine tendsto_inner_of_slices _ hL hx ?_ _ (fun τ hτ =>
    hf τ fun i => (hv _).1.trans_lt (hτ i (Set.mem_univ _)).1)
  intro e
  obtain ⟨B,hi,hb⟩ := BoxTrace.ray_bound _ (d.marked_bound hc) hL hv e.val
  refine ⟨B,hi,fun a ha hle => ⟨?_,hb a ha hle⟩⟩
  have hm : MeasurableSet (ratios x y e.val) := measurableSet_region _ _
  refine hi.mono' (ContinuousOn.aestronglyMeasurable ?_ hm)
    ((ae_restrict_iff' hm).mpr (.of_forall (hb a ha hle)))
  exact ((d.faces_continuous e.val a ha hle).comp
    (continuous_rescale (x ∘ e.val.succAbove) a).continuousOn
    (fun _ hu => rescale_mem hv ha hle hu)).const_smul (∏ i, BoxTrace.factor (x ∘ e.val.succAbove) a i)


end HTProof.Graph.Defect.Corner
end

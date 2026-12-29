module

public import HTProof.Universal.DefectCornerBound

/-!
# The lower faces with a fixed time outside

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). This is the statement
`Diagram.ray_zero` of `DefectEliminate.lean` for the fluxes on the face `{t_ω = L}` of a `Corner`.
Let the times of a proper nonempty set of edges tend to zero with fixed ratios, and suppose that `ω`
does not belong to this set. Then the flux on the lower face, multiplied by the Jacobian, tends to
zero unless the set is a maximal tight set of edges in the sense of `Diagram.Maximal` (`ray_zero`).
For the proof one uses that the replacement of `t_ω` by `L` does not change the other times
(`freeze_ray`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Corner
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function
variable {h t r s : ℕ} (d : Corner h t r s) (hc : 0 < r+s)
  {x y : Times (d.m+1)} {S : Finset (Fin (d.m+1))} {e : Fin (d.m+1)}

/-- Let `ω` not belong to the edges whose times tend to zero. If `t_ω` is replaced by `L`, the times
are again given by ratios of times, scaled in the same way. -/
theorem freeze_ray (hv : Valid d.L x y) (hi : d.ω ∉ zeros x)
    (he : e ∈ zeros x) {a : ℝ} {u : Times d.m} (hu : u ∈ ratios x y e) :
    ∃ v ∈ ratios x (update y d.ω d.L) e, d.freeze (Fin.insertNth (α := fun _ => ℝ) e a
      (rescale (x ∘ e.succAbove) a u)) =
      Fin.insertNth (α := fun _ => ℝ) e a (rescale (x ∘ e.succAbove) a v) := by
  have hn : d.ω ≠ e := fun h => hi (h.symm ▸ he)
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hn
  have hx : (x ∘ e.succAbove) l ≠ 0 := by simpa [hl,mem_zeros] using hi
  have hh (j) (hj : j ≠ l) : e.succAbove j ≠ d.ω :=
    hl ▸ Fin.succAbove_right_injective.ne hj
  refine ⟨update u l d.L,?_,?_⟩
  · intro i hi'
    by_cases h : i = l
    · subst i
      simp only [shrink,ite_eq_right (show x d.ω ≠ 0 by simpa [mem_zeros] using hi),update_self,Set.mem_Ioc,comp_apply,hl]
      exact ⟨(hv d.ω).2.1.trans_le (hv d.ω).2.2,le_rfl⟩
    · have horig := hu i hi'
      simp only [comp_apply,shrink,update_of_ne (hh i h),update_of_ne h] at horig ⊢
      exact horig
  · apply funext
    rw [Fin.forall_iff_succAbove e]
    refine ⟨by simp [freeze,hn.symm],fun i => ?_⟩
    by_cases h : i = l
    · subst i
      rw [Fin.insertNth_apply_succAbove,rescale,BoxTrace.factor,ite_eq_right hx,one_mul,update_self,
        freeze,hl,update_self]
    · simp only [freeze,update_of_ne (hh i h),Fin.insertNth_apply_succAbove,rescale,update_of_ne h]

include hc

/-- **The flux on the lower face tends to zero**, if `ω` does not belong to the set of edges whose
times tend to zero, and this set is not maximal. -/
theorem ray_zero (hv : Valid d.L x y) (hi : d.ω ∉ zeros x)
    (he : e ∈ zeros x) (hproper : zeros x ≠ Finset.univ) (hx : ¬d.Maximal (zeros x))
    {u : Times d.m} (hu : u ∈ ratios x y e) :
    Tendsto (fun a => ray d.faces x e a u) (𝓝[>] 0) (𝓝 0) := by
  have hL := d.pos
  have hne : e ≠ d.ω := fun h => hi (h ▸ he)
  by_cases hs : Survives d.D d.G h t r s
  case neg =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hL] with a ha
    have h := fun i => (rescale_mem hv ha.1 ha.2 hu i (Set.mem_univ _)).1
    simp only [ray,faces,frozen,comp_apply,d.vector_zero hs e (d.freeze_pos (insertNth_pos e ha.1 h)),smul_zero]
  obtain ⟨f,hf,hmark⟩ := d.choose_mark hs he hx
  obtain ⟨η,hη,_,hηx⟩ := hv.exists_floor
  obtain ⟨C,hC,hb⟩ := d.interior_bound hc hL f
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
  have hv' : v ∈ BoxTrace.cube (Fin d.m) d.L := rescale_mem hv ha.1 ha.2 hu
  have ht : ∀ i, 0 < z i := insertNth_pos e ha.1 fun i => (hv' i (Set.mem_univ _)).1
  obtain ⟨w,hw,heq⟩ := d.freeze_ray (a := a) hv hi he hu
  obtain ⟨σ,j,hm,hj,hlow,hp⟩ := sort_ray he hproper hηx ha.1 ha'.2 hw
  rw [← heq] at hm hlow
  have htop : ∀ i, z i ≤ d.L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [z,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    exact ⟨ha.2,fun i => (hv' i (Set.mem_univ _)).2⟩
  obtain ⟨l,hl,hgap⟩ : ∃ l, η ≤ d.freeze z (σ l) ∧ FaceGap false d.D d.G h t r s f σ l := by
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
  have hh := hb _ (d.freeze_pos ht) (d.freeze_le htop) σ hm l hgap e
  rw [hmark _ (d.freeze_pos ht),mul_right_comm] at hh
  have h := d.shrink_bound ht htop hC hne e hh
  rw [mul_right_comm,show z e = a by simp [z]] at h
  rw [le_div_iff₀ (mul_pos hprod (Real.sqrt_pos.mpr hη)),← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl)
    (mul_nonneg (norm_nonneg _) hprod.le)) ?_
  rw [norm_ray_prod _ _ _ ha.1]
  simpa only [z,v,prod_erase_insertNth,Fin.insertNth_apply_same] using! h

end HTProof.Graph.Defect.Corner
end

module

public import HTProof.Analysis.BoxResidue

/-!
# Additive functions of boxes and their first nonzero trace

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `F(a, b)` be a function of
the boxes `∏_i (a_i, b_i]` in the cube `(0, L]^ι` which is additive when a box is cut (`Splits`).
Let `zeros a` be the set of the sides which touch zero. The trace of `F` at the box is the limit of
its values when the upper endpoints of these sides are replaced by a common value `r → 0`
(`BoxTrace.shrink`).

* If `F` vanishes on every box with fewer zeros, that is, with a proper subset of `zeros a`, the
  trace is the value `F(a, b)` itself (`Splits.first`).
* If `F` vanishes on the boxes without zeros, and all traces for nonempty subsets of `zeros a` are
  zero, then `F(a, b) = 0` (`Splits.vanish_below`).
* Let `F` be the flux of a form through the faces of a box away from zero, minus the integral of its
  differential (`BoxTrace.defect`). If its trace is `z`, the integrals over the faces at the small
  height `r` tend to `z` (`inner_of_defect`). This is the converse of `tendsto_defect` in
  `BoxResidue.lean`.
-/

@[expose] public section
namespace HTProof.BoxTrace
open MeasureTheory Filter Topology Function
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ}
  {a b : ι → ℝ} {F : (ι → ℝ) → (ι → ℝ) → ℂ}

/-- **The first nonzero trace.** Let the additive function `F` vanish on all boxes whose set of
zeros is a proper subset of `zeros a`. Then the value of `F` does not change if the sides which
touch zero shrink. So the trace at the box is `F a b`. -/
theorem Splits.first (hF : Splits L F) (h : Valid L a b)
    (hzero : ∀ x y, Valid L x y → zeros x ⊂ zeros a → F x y = 0) :
    Tendsto (fun r => F a (shrink a b r)) (𝓝[>] 0) (𝓝 (F a b)) := by
  generalize he : zeros a = S at hzero
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < b i := by
    refine eventually_all.mpr fun i => ?_
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT ((h i).1.trans_lt (h i).2.1)) fun _ hr => hr.2

  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hb] with r hr hrb
  have hr0 : 0 < r := hr
  have aux (s : Finset ι) (hs' : s ⊆ S) :
      F a b = F a (fun j => if j ∈ s then r else b j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hi' =>
      have his : i ∈ S := hs' (Finset.mem_insert_self i s)
      have hai : a i = 0 := (mem_zeros i).mp (he.symm ▸ his)
      have hsub : s ⊆ S := (Finset.subset_insert i s).trans hs'
      let b' := fun j => if j ∈ s then r else b j
      have hv : Valid L a b' := by
        intro j
        by_cases hj : j ∈ s
        · have haj : a j = 0 := (mem_zeros j).mp (he.symm ▸ hsub hj)
          simpa only [b', ite_eq_left hj, haj] using
            And.intro le_rfl (And.intro hr0 ((hrb j).le.trans (h j).2.2))
        · simpa only [b', ite_eq_right hj] using h j
      have hl : a i < r := hai ▸ hr0
      have hu : r < b' i := by simpa [b', hi] using hrb i
      have hz : zeros (update a i r) ⊂ S := by
        rw [← he]
        refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
        · intro j hj
          by_cases hji : j = i
          · simp [hji, hai]
          · simpa [update_of_ne hji] using hj
        · intro hsub
          have hi0 := hsub ((mem_zeros _).mpr hai)
          simp [hr0.ne'] at hi0
      have hupdate : update b' i r = (fun j => if j ∈ insert i s then r else b j) := by
        funext j
        by_cases hji : j = i <;> simp [hji, b']
      exact (hi' hsub).trans ((hF hv i r hl hu).trans (by
        rw [hzero _ _ (hv.right i hl hu) hz, add_zero, hupdate]))
  unfold shrink
  simpa only [← he, mem_zeros] using aux S (Finset.Subset.refl _)

/-- **An additive function vanishes on a box** if it vanishes on the boxes away from zero and all
its traces for the nonempty subsets of `zeros a` are zero. -/
theorem Splits.vanish_below (hF : Splits L F) (h : Valid L a b)
    (hin : ∀ x y, Valid L x y → zeros x = ∅ → F x y = 0)
    (hl : ∀ x y, Valid L x y → (zeros x).Nonempty → zeros x ⊆ zeros a →
      Tendsto (fun r => F x (shrink x y r)) (𝓝[>] 0) (𝓝 0)) : F a b = 0 := by
  generalize he : zeros a = S at hl
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact hin _ _ h he
    refine tendsto_nhds_unique (hF.first h ?_) (hl a b h (he.symm ▸ hs) he.subset)
    intro x y hv hx
    rw [he] at hx
    exact ih _ hx hv rfl (fun u v huv hu hsub => hl _ _ huv hu (hsub.trans hx.1))

section
variable {m : ℕ} {a b : Fin (m+1) → ℝ}
  {F : Fin (m+1) → ℝ → (Fin m → ℝ) → ℂ} {g : (Fin (m+1) → ℝ) → ℂ}

/-- **The flux through the faces at a small height.** Let the flux through the faces away from zero
minus the integral of the differential, `defect F g`, have the limit `z` when the sides which touch
zero shrink. Then the integrals over the faces at the small height `r`, `inner F a b r`, tend to
`z`. The other faces and the volume do not contribute in the limit. -/
theorem inner_of_defect (hF : FaceIntegrable L F) (hg : IntegrableOn g (cube _ L))
    (h : Valid L a b) (hs : (zeros a).Nonempty) {z : ℂ}
    (hz : Tendsto (fun r => defect F g a (shrink a b r)) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (inner F a b) (𝓝[>] 0) (𝓝 z) := by
  let outer := fun r => ∑ e ∈ (zeros a)ᶜ, (side F e (b e) a (shrink a b r) -
    side F e (a e) a (shrink a b r))
  have ho : Tendsto outer (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_finsetSum (zeros a)ᶜ fun e he => by
      have hn : a e ≠ 0 := fun he' => Finset.mem_compl.mp he ((mem_zeros _).mpr he')
      exact (side_vanish hF h hs e hn _ (h e).2.2).sub
        (side_vanish hF h hs e hn _ ((h e).2.1.le.trans (h e).2.2))
    simpa only [sub_self, Finset.sum_const_zero] using ht
  obtain ⟨i, hi⟩ := hs
  have hv := integral_vanish hg (fun _ => a) (shrink a b) h.shrink i
    (fun _ => ite_eq_left ((mem_zeros _).mp hi))
  have ht := (hz.add hv).sub ho
  rw [add_zero,sub_zero] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  rw [sub_eq_iff_eq_add,← eq_sub_iff_add_eq]
  dsimp only [defect, inner, outer]
  rw [← Finset.sum_add_sum_compl (zeros a)]
  congr 2
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only [side, shrink, (mem_zeros e).mp he, ↓reduceIte, show 0 < r from hr,
      lt_self_iff_false, sub_zero]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [show shrink a b r e = b e from ite_eq_right
      (fun h => Finset.mem_compl.mp he ((mem_zeros _).mpr h))]

end
end HTProof.BoxTrace

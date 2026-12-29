module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reconstructing an additive function of boxes from its boundary traces

Layer A. An additive function vanishing on interior boxes is determined by its
limits when the sides touching zero shrink together. The other intervals are
held fixed away from zero. The proof uses induction on the number of sides
touching zero and needs no uniform convergence in the other endpoints.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a b : ι → ℝ} {L : ℝ}

/-- The intervals are open at the lower endpoint and closed at the upper endpoint. -/
def region (a b : ι → ℝ) : Set (ι → ℝ) := Set.pi Set.univ fun i => Set.Ioc (a i) (b i)

omit [DecidableEq ι] in
theorem measurableSet_region (a b : ι → ℝ) : MeasurableSet (region a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- **New names of the variables** do not change the integrals over a box with equal sides. -/
theorem region_reindex {p : ℕ} {I : Type} [Fintype I] (σ : Fin p ≃ I) (c L : ℝ)
    (g : (Fin p → ℝ) → ℂ) :
    (IntegrableOn g (region (fun _ => c) fun _ => L) →
      IntegrableOn (fun u => g (u ∘ σ)) (region (fun _ : I => c) fun _ => L)) ∧
    (∫ u in region (fun _ : I => c) (fun _ => L), g (u ∘ σ)) =
      ∫ t in region (fun _ : Fin p => c) (fun _ => L), g t := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin p => ℝ) σ.symm
  have hφ (u : I → ℝ) : φ u = u ∘ σ := by
    funext j
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin p => ℝ) σ.symm u (σ j)
    rw [σ.symm_apply_apply] at h
    exact h
  let B := region (fun _ : Fin p => c) (fun _ => L)
  have he : φ ⁻¹' B = region (fun _ => c) (fun _ => L) := by
    ext u
    simp only [Set.mem_preimage, hφ, B, region, Set.mem_pi, Set.mem_univ, true_implies,
      Function.comp_apply]
    exact (σ.surjective.forall (p := fun i => u i ∈ Set.Ioc c L)).symm
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin p => ℝ) σ.symm
  constructor
  · intro hi
    have hj := (hm.integrableOn_comp_preimage φ.measurableEmbedding (s := B) (f := g)).mpr hi
    rw [he] at hj
    simpa only [Function.comp_def, hφ, B] using hj
  · have h := hm.setIntegral_preimage_emb φ.measurableEmbedding g B
    rw [he] at h
    simpa only [Function.comp_def, hφ, B] using h

/-- The box between `a` and `b` lies in the cube of side `L`, with positive sides. -/
def Valid (L : ℝ) (a b : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ L

def cube (ι : Type*) (L : ℝ) : Set (ι → ℝ) := region 0 (fun _ => L)

omit [Fintype ι] [DecidableEq ι] in
theorem Valid.subset (h : Valid L a b) : region a b ⊆ cube ι L := fun _ ht i hi =>
  ⟨(h i).1.trans_lt (ht i hi).1, (ht i hi).2.trans (h i).2.2⟩

omit [Fintype ι] in
theorem Valid.left (h : Valid L a b) (i : ι) {c : ℝ} (hl : a i < c) (hr : c < b i) :
    Valid L a (update b i c) := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [update_self]
    exact ⟨(h i).1, hl, hr.le.trans (h i).2.2⟩
  · rw [update_of_ne hj]
    exact h j

omit [Fintype ι] in
theorem Valid.right (h : Valid L a b) (i : ι) {c : ℝ} (hl : a i < c) (hr : c < b i) :
    Valid L (update a i c) b := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [update_self]
    exact ⟨(h i).1.trans hl.le, hr, (h i).2.2⟩
  · rw [update_of_ne hj]
    exact h j

/-- The indices of the sides meeting the boundary of the positive orthant. -/
noncomputable def zeros (a : ι → ℝ) := Finset.univ.filter fun i => a i = 0

omit [DecidableEq ι] in
@[simp] theorem mem_zeros (i : ι) : i ∈ zeros a ↔ a i = 0 := by simp [zeros]

noncomputable def shrink (a b : ι → ℝ) (r : ℝ) (i : ι) : ℝ := if a i = 0 then r else b i

/-- Additivity for cuts parallel to a coordinate hyperplane. -/
def Splits (L : ℝ) (F : (ι → ℝ) → (ι → ℝ) → ℂ) : Prop :=
  ∀ ⦃a b⦄, Valid L a b → ∀ i c, a i < c → c < b i →
    F a b = F a (update b i c) + F (update a i c) b

theorem integral_split {f : (ι → ℝ) → ℂ} (hf : IntegrableOn f (cube ι L)) :
    Splits L (fun a b => ∫ t in region a b, f t) := by
  intro a b h i c hl hr
  have he : region a b = region a (update b i c) ∪ region (update a i c) b := by
    ext t
    constructor
    · intro ht
      by_cases hc : t i ≤ c
      · left
        intro j hj
        refine ⟨(ht j hj).1, ?_⟩
        by_cases hji : j = i
        · simpa [hji] using hc
        · rw [update_of_ne hji]
          exact (ht j hj).2
      · right
        intro j hj
        refine ⟨?_, (ht j hj).2⟩
        by_cases hji : j = i
        · simpa [hji] using lt_of_not_ge hc
        · rw [update_of_ne hji]
          exact (ht j hj).1
    · rintro (ht | ht) j hj
      · refine ⟨(ht j hj).1, (ht j hj).2.trans ?_⟩
        by_cases hji : j = i
        · simpa [hji] using hr.le
        · rw [update_of_ne hji]
      · refine ⟨lt_of_le_of_lt ?_ (ht j hj).1, (ht j hj).2⟩
        by_cases hji : j = i
        · simpa [hji] using hl.le
        · rw [update_of_ne hji]
  have hdis : Disjoint (region a (update b i c)) (region (update a i c) b) := by
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    have hle := (ht i (Set.mem_univ _)).2
    have hlt := (ht' i (Set.mem_univ _)).1
    rw [update_self] at hle hlt
    exact (not_lt_of_ge hle) hlt
  dsimp only
  rw [he]
  exact setIntegral_union hdis (measurableSet_region _ _)
    (hf.mono_set (h.left i hl hr).subset) (hf.mono_set (h.right i hl hr).subset)

variable {F G : (ι → ℝ) → (ι → ℝ) → ℂ}

private theorem Splits.zero (hF : Splits L F)
    (hin : ∀ a b, Valid L a b → zeros a = ∅ → F a b = 0)
    (hlim : ∀ a b, Valid L a b → (zeros a).Nonempty →
      Tendsto (fun r => F a (shrink a b r)) (𝓝[>] 0) (𝓝 0))
    (h : Valid L a b) : F a b = 0 := by
  generalize he : zeros a = S
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact hin a b h he
    have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < b i := by
      refine eventually_all.mpr fun i => ?_
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT ((h i).1.trans_lt (h i).2.1)) fun _ hr => hr.2
    have ht : Tendsto (fun r => F a (shrink a b r)) (𝓝[>] 0) (𝓝 (F a b)) := by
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
            rw [ih _ hz (hv.right i hl hu) rfl, add_zero, hupdate]))
      unfold shrink
      simpa only [← he, mem_zeros] using aux S (Finset.Subset.refl _)
    exact tendsto_nhds_unique ht (hlim a b h (he.symm ▸ hs))

theorem eq_of_traces (hF : Splits L F) (hG : Splits L G)
    (hin : ∀ a b, Valid L a b → zeros a = ∅ → F a b = G a b)
    (hlim : ∀ a b, Valid L a b → (zeros a).Nonempty →
      Tendsto (fun r => F a (shrink a b r) - G a (shrink a b r)) (𝓝[>] 0) (𝓝 0))
    (h : Valid L a b) : F a b = G a b := by
  refine sub_eq_zero.mp (Splits.zero (F := fun x y => F x y - G x y) ?_
    (fun x y hxy he => sub_eq_zero.mpr (hin x y hxy he)) hlim h)
  intro x y hxy i c hl hu
  dsimp only
  rw [hF hxy i c hl hu, hG hxy i c hl hu]
  ring

omit [DecidableEq ι] in
/-- An integrable density gives zero mass to a box as any one upper endpoint
tends to zero. This applies even when the other intervals vary. -/
theorem integral_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (cube ι L))
    (A B : ℝ → ι → ℝ) (hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), Valid L (A r) (B r))
    (j : ι) (hj : ∀ r, B r j = r) :
    Tendsto (fun r => ∫ t in region (A r) (B r), f t) (𝓝[>] 0) (𝓝 0) := by
  have hm : MeasurableSet (cube ι L) := measurableSet_region _ _
  let U := fun r => region (A r) (B r)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (cube ι L))
    (l := 𝓝[>] (0 : ℝ)) (F := fun r => (U r).indicator f) (f := fun _ => 0)
    (fun t => ‖f t‖) (Eventually.of_forall fun _ =>
      hf.aestronglyMeasurable.indicator (measurableSet_region _ _)) ?_ hf.norm ?_
  · rw [integral_zero] at ht
    refine ht.congr' (hv.mono fun r hr => ?_)
    dsimp only [U]
    rw [integral_indicator (measurableSet_region _ _),
      Measure.restrict_restrict (measurableSet_region _ _), Set.inter_eq_left.mpr hr.subset]
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun t => by
      simp only [Set.indicator]
      split
      · exact le_rfl
      · exact (norm_zero.le.trans (norm_nonneg _))
  · refine (ae_restrict_iff' hm).mpr (.of_forall fun t ht => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < t j from (ht j (Set.mem_univ _)).1)] with r hr
    exact (Set.indicator_of_notMem (show t ∉ U r from fun h =>
      (not_le.mpr hr.2) ((h j (Set.mem_univ _)).2.trans_eq (hj r))) f).symm

omit [DecidableEq ι] in
theorem Valid.shrink (h : Valid L a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Valid L a (BoxTrace.shrink a b r) := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [Ioo_mem_nhdsGT ((h j).1.trans_lt (h j).2.1)] with r hr
  unfold BoxTrace.shrink
  split
  · rename_i hj
    exact ⟨(h j).1, hj ▸ hr.1, hr.2.le.trans (h j).2.2⟩
  · exact h j

/-- A density on the open face with precisely the coordinates in `S` zero. -/
abbrev Density (S : Finset ι) := (↥(Sᶜ) → ℝ) → ℂ

noncomputable def mass (S : Finset ι) (f : Density S) (a b : ι → ℝ) : ℂ :=
  if S ⊆ zeros a then ∫ t in region (fun j : ↥(Sᶜ) => a j) (fun j => b j), f t else 0

theorem splits_mass (S : Finset ι) {f : Density S} (hf : IntegrableOn f (cube _ L)) :
    Splits L (mass S f) := by
  intro a b h i c hl hr
  have hc : 0 < c := (h i).1.trans_lt hl
  unfold mass
  have hs : S ⊆ zeros (update a i c) ↔ S ⊆ zeros a ∧ i ∉ S := by
    constructor
    · intro h'
      have hi : i ∉ S := fun hi => hc.ne' (by simpa using h' hi)
      refine ⟨?_, hi⟩
      intro j hj
      simpa [update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))] using h' hj
    · rintro ⟨h', hi⟩ j hj
      simpa [update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))] using h' hj
  simp only [hs]
  by_cases hS : S ⊆ zeros a
  · by_cases hi : i ∈ S
    · have he : (fun j : ↥(Sᶜ) => update b i c j) = fun j : ↥(Sᶜ) => b j := by
        funext j
        rw [update_of_ne (show j.val ≠ i from fun hji => Finset.mem_compl.mp j.prop (hji.symm ▸ hi))]
      simp [hS, hi, he]
    · let j : ↥(Sᶜ) := ⟨i, Finset.mem_compl.mpr hi⟩
      have hu (d : ι → ℝ) : (fun p : ↥(Sᶜ) => update d i c p) =
          update (fun p : ↥(Sᶜ) => d p) j c :=
        update_comp_eq_of_injective d Subtype.val_injective j c
      simp only [hS, hi, not_false_eq_true, and_self, ↓reduceIte, hu]
      exact integral_split hf (a := fun p => a p) (b := fun p => b p)
        (fun p => h p) j c hl hr
  · simp [hS]

noncomputable def total (f : ∀ S : Finset ι, Density S) (a b : ι → ℝ) : ℂ :=
  ∑ S : Finset ι, mass S (f S) a b

theorem tendsto_total {f : ∀ S : Finset ι, Density S}
    (hf : ∀ S, IntegrableOn (f S) (cube _ L)) (h : Valid L a b) :
    Tendsto (fun r => total f a (shrink a b r)) (𝓝[>] 0)
      (𝓝 (mass (zeros a) (f (zeros a)) a b)) := by
  have ht : Tendsto (fun r => total f a (shrink a b r)) (𝓝[>] 0)
      (𝓝 (∑ S, if S = zeros a then mass S (f S) a b else 0)) := by
    refine tendsto_finsetSum _ fun S _ => ?_
    by_cases he : S = zeros a
    · subst S
      have hfix (r : ℝ) : (fun j : ↥(zeros a)ᶜ => shrink a b r j) = fun j : ↥(zeros a)ᶜ => b j := by
        funext j
        exact ite_eq_right (fun hj => Finset.mem_compl.mp j.prop ((mem_zeros _).mpr hj))
      simp only [mass, hfix, ↓reduceIte]
      exact tendsto_const_nhds
    rw [ite_eq_right he]
    by_cases hs : S ⊆ zeros a
    · obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
      simp only [mass, ite_eq_left hs]
      exact integral_vanish (hf S) (fun _ j => a j) (fun r j => shrink a b r j)
        (h.shrink.mono fun _ hr j => hr j) ⟨i, Finset.mem_compl.mpr hi'⟩
        (fun _ => ite_eq_left ((mem_zeros i).mp hi))
    · simp only [mass, ite_eq_right hs]
      exact tendsto_const_nhds
  simpa using ht

theorem eq_total {f : ∀ S : Finset ι, Density S} (hf : ∀ S, IntegrableOn (f S) (cube _ L))
    (hF : Splits L F)
    (hin : ∀ a b, Valid L a b → zeros a = ∅ → F a b = 0) (h0 : f ∅ = 0)
    (hlim : ∀ a b, Valid L a b → (zeros a).Nonempty →
      Tendsto (fun r => F a (shrink a b r)) (𝓝[>] 0) (𝓝 (mass (zeros a) (f (zeros a)) a b)))
    (h : Valid L a b) : F a b = total f a b := by
  refine eq_of_traces hF ?_ ?_ (fun x y hv hs => ?_) h
  · intro x y hv i c hl hr
    unfold total
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => splits_mass S (hf S) hv i c hl hr
  · intro x y hv he
    rw [hin x y hv he]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hs : S = ∅
    · subst S
      simp [mass, h0]
    · simp [mass, he, hs]
  · simpa only [sub_self] using (hlim x y hv hs).sub (tendsto_total hf hv)

end HTProof.BoxTrace

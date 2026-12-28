module

public import HTProof.Universal.GraphCornerGap

/-!
# Vanishing of all nonmaximal collision traces

Layer U, statement U7. Sort the inner and exterior times separately.
The last inner edge is the lower mark. A strict rank inequality or a
transfer of the mark gives square-root decay at each fixed ratio.
The fixed upper mark can be imposed by setting one exterior ratio to one.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace Function

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))
  {x y : Fin (m + 1) → ℝ} {e : Fin (m + 1)}

private theorem tendsto_double_mark (hg : G.Connected) (hs : G.Sparse H T) (hd : 0 < H + T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1)) (hv : Valid 1 x y)
    (he : e ∈ zeros x) (hproper : zeros x ≠ Finset.univ) (hc : ¬G.MaximalTight H T (zeros x))
    {u : Fin m → ℝ} (hu : u ∈ ratios x y e) :
    Tendsto (fun r => ray (fun j c v => cornerCoeff i j (G.omegaD T lam z q (j.insertNth c v)))
      x e r u) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨f, hf, hmark⟩ := G.corner_mark_choice hg hs he hc lam z q i
  obtain ⟨η, hη, _, hηx⟩ := hv.exists_floor
  obtain ⟨C, _, hb⟩ := G.corner_gap_bound hg hs lam z q i f
  have hprod : 0 < ∏ j, u j := Finset.prod_pos fun i _ =>
    (ratios_subset hv e hu i (Set.mem_univ _)).1
  have hsq : Tendsto (fun r : ℝ => C * Real.sqrt r / ((∏ j, u j) * Real.sqrt η))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).const_mul C).div_const
      ((∏ j, u j) * Real.sqrt η)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), Ioo_mem_nhdsGT hη] with r hr hr'
  let v := rescale (x ∘ e.succAbove) r u
  let t := Fin.insertNth (α := fun _ => ℝ) e r v
  have hv' : v ∈ cube (Fin m) 1 := rescale_mem hv hr.1 hr.2 hu
  have ht : ∀ i, 0 < t i := insertNth_pos e hr.1 fun i => (hv' i (Set.mem_univ _)).1
  obtain ⟨σ, j, hm, hj, hlow, hp⟩ := sort_ray he hproper hηx hr.1 hr'.2 hu
  have htop : ∀ i, t i ≤ 1 := by
    rw [Fin.forall_iff_succAbove e]
    simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨hr.2, fun i => (hv' i (Set.mem_univ _)).2⟩
  obtain ⟨l, hl, hgap⟩ : ∃ l, η ≤ t (σ l) ∧
      (G.permEdges σ).RankGap (H + T) (σ.symm f) l := by
    rcases hf with ⟨rfl, hnc⟩ | hout
    · exact ⟨j, hlow, G.gap_of_not_critical_plane hd hs hnc σ j hj hp⟩
    · have hle : j ≤ σ.symm f := by
        apply le_of_not_gt
        intro hlt
        have h := (hp (σ.symm f)).mpr hlt
        rw [σ.apply_symm_apply] at h
        exact hout h
      exact ⟨σ.symm f, hlow.trans (hm hle), fun _ h1 h2 => False.elim (by omega)⟩
  have h := hb t (fun a _ => ⟨ht a,htop a⟩) σ hm l hgap e
  rw [hmark t ht] at h
  rw [le_div_iff₀ (mul_pos hprod (Real.sqrt_pos.mpr hη)), ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl)
    (mul_nonneg (norm_nonneg _) hprod.le)) ?_
  rw [norm_ray_prod _ _ _ hr.1]
  simpa only [t, v, prod_erase_insertNth, Fin.insertNth_apply_same] using h

theorem tendsto_corner_ray_of_not_maximal (hg : G.Connected) (hs : G.Sparse H T)
    (hd : 0 < H + T) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1)) (hv : Valid 1 x y)
    (he : e ∈ zeros x) (hi : i ∉ zeros x) (hc : ¬G.MaximalTight H T (zeros x))
    {u : Fin m → ℝ} (hu : u ∈ ratios x y e) :
    Tendsto (fun r => ray (face ((G.omegaD T lam z q).onSide i 1)) x e r u)
      (𝓝[>] 0) (𝓝 0) := by
  have hproper : zeros x ≠ Finset.univ := fun h => hi (h.symm ▸ Finset.mem_univ _)
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ e from fun h => hi (h.symm ▸ he))
  have hx : x (e.succAbove j) ≠ 0 := fun h => hi ((mem_zeros _).mpr h)
  have hv' : Valid 1 x (fun _ => 1) :=
    fun l => ⟨(hv l).1, (hv l).2.1.trans_le (hv l).2.2, le_rfl⟩
  have hu' : update u j 1 ∈ ratios x (fun _ => 1) e := by
    intro l hl
    simp only [shrink, Function.comp_apply, ite_self]
    obtain rfl | h := eq_or_ne l j
    · rw [update_self]
      exact ⟨(hv' _).2.1, le_rfl⟩
    rw [update_of_ne h]
    exact ⟨(hu l hl).1, by simpa using (ratios_subset hv e hu l hl).2⟩
  refine (G.tendsto_double_mark hg hs hd lam z q (e.succAbove j) hv' he hproper hc hu').congr'
    (.of_forall fun r => ?_)
  have hf : e.insertNth (α := fun _ => ℝ) r (rescale (x ∘ e.succAbove) r (update u j 1)) =
      update (e.insertNth r (rescale (x ∘ e.succAbove) r u)) (e.succAbove j) 1 := by
    funext l
    obtain rfl | h := eq_or_ne l e
    · rw [update_of_ne (Fin.succAbove_ne _ j).symm, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    obtain rfl | h' := eq_or_ne l j
    · simp [rescale, factor, hx]
    rw [update_of_ne (show e.succAbove l ≠ e.succAbove j from fun heq => h' (Fin.succAbove_right_injective heq)),
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    simp [rescale, h']
  simp only [ray, hf]
  rfl


/-- The local statement for a single exterior mark. -/
def IsCornerDensity (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (i : Fin (m + 1)) (S : Finset (Fin (m + 1))) (f : Density S) : Prop :=
  IntegrableOn f (cube _ 1) ∧
    ∀ a b, Valid 1 a b → zeros a = S →
      ∃ p : Fin (m + 1) → (Fin m → ℝ) → ℂ,
        (∀ e ∈ S, ∀ u ∈ ratios a b e,
          Tendsto (fun r => ray (face ((G.omegaD T lam z q).onSide i 1)) a e r u)
            (𝓝[>] 0) (𝓝 (p e u))) ∧
        ∑ e ∈ S, ∫ u in ratios a b e, p e u = mass S f a b

/-- The sum of the integrated densities over the exterior marks. -/
def IsCornerContribution (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (S : Finset (Fin (m + 1))) (A : ℂ) : Prop :=
  ∃ f : Fin (m + 1) → Density S,
    (∀ i ∈ Sᶜ, G.IsCornerDensity T lam z q i S (f i)) ∧
    ∑ i ∈ Sᶜ, ∫ t in cube _ 1, f i t = A

theorem quadratic_of_maximal_rays (hg : G.Connected) (hs : G.Sparse H T)
    (hd : 0 < H + T) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (A : Finset (Fin (m + 1)) → ℂ)
    (ha : ∀ S ∈ G.properBlocks H T, G.IsCornerContribution T lam z q S (A S)) :
    ∑ S ∈ G.properBlocks H T, A S = 0 := by
  classical
  choose g hg' hsum using ha
  let f : Fin (m + 1) → ∀ S : Finset (Fin (m + 1)), Density S := fun i S =>
    if h : S ∈ G.properBlocks H T then if i ∈ S then 0 else g S h i else 0
  have hu (i S) (hi : i ∈ S) : f i S = 0 := by simp [f,hi]
  have hz (i S) (h : S ∉ G.properBlocks H T) : f i S = 0 := by simp [f,h]
  have hf (i S) (h : S ∈ G.properBlocks H T) (hi : i ∉ S) :
      G.IsCornerDensity T lam z q i S (f i S) := by
    simpa only [f, dite_eq_left h, ite_eq_right hi] using hg' S h i (Finset.mem_compl.mpr hi)
  have hi (i S) : IntegrableOn (f i S) (cube _ 1) := by
    by_cases h : S ∈ G.properBlocks H T
    · by_cases h' : i ∈ S
      · rw [hu i S h']
        exact integrableOn_zero
      exact (hf i S h h').1
    rw [hz i S h]
    exact integrableOn_zero
  have h0 (i) : f i ∅ = 0 := hz i ∅ fun h =>
    Finset.not_nonempty_empty ((G.mem_properBlocks _).mp h).2.2.1
  have heq : ∑ S ∈ G.properBlocks H T, A S = ∑ S, ∑ i, ∫ t in cube _ 1, f i S t := by
    refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (G.properBlocks H T))
      (f := fun S => ∑ i, ∫ t in cube _ 1, f i S t)
      (fun S _ h => by simp [fun i => hz i S h]))
    refine Finset.sum_congr rfl fun S h => ?_
    rw [← hsum S h]
    refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ Sᶜ)
      (f := fun i => ∫ t in cube _ 1, f i S t)
      (fun i _ h' => by rw [hu _ _ (by simpa using h')]; simp))
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [f, dite_eq_left h, ite_eq_right (Finset.mem_compl.mp hi)]
  rw [heq]
  refine G.quadratic_of_corner_rays hg hs lam z q f hi h0 hu ?_
  intro i a b hv _ hia
  by_cases h : zeros a ∈ G.properBlocks H T
  · exact (hf i _ h hia).2 a b hv rfl
  have hc : ¬G.MaximalTight H T (zeros a) := fun hh =>
    h ((G.mem_properBlocks _).mpr ⟨fun he => hia (he.symm ▸ Finset.mem_univ _), hh⟩)
  refine ⟨fun _ _ => 0, fun e he u hu' =>
    G.tendsto_corner_ray_of_not_maximal hg hs hd lam z q i hv he hia hc hu', ?_⟩
  rw [hz _ _ h]
  simp [mass]

end HTProof.Graph

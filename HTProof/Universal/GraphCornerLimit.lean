module

public import HTProof.Universal.GraphCornerExterior
public import HTProof.Universal.GraphCornerLaman
public import HTProof.Analysis.BoxRayDensity

/-!
# The quadratic relation from pointwise limits alone

Layer U, statement U7. Each limiting corner is absolutely integrable
over the full unit cube, including all exterior times. Fubini gives
the local densities needed in the box argument. The sum of the
integrated limits therefore vanishes without any assumption on
their regularity or on simultaneous collisions.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} {S : Finset (Fin (m + 1))}

theorem BoxTrace.integrableOn_ray_limit
    (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ) (e : ↥S)
    (hm : MarkedBound F 1) (he : ExteriorBound F S 1 e.val)
    (hc : ∀ r, 0 < r → r ≤ 1 → ContinuousOn (F e.val r) (cube _ 1))
    {p : (Fin m → ℝ) → ℂ}
    (hp : ∀ u ∈ cube (Fin m) 1,
      Tendsto (fun r => ray F (mask S) e.val r u) (𝓝[>] 0) (𝓝 (p u))) :
    IntegrableOn p (cube _ 1) := by
  obtain ⟨B,hB,hb⟩ := BoxTrace.maximal_ray_bound F one_pos e hm he
  rw [max_self] at hB
  have hmeas : MeasurableSet (cube (Fin m) 1) := measurableSet_region _ _
  refine hB.mono' ?_ ((ae_restrict_iff' hmeas).mpr (.of_forall fun u hu => ?_))
  · let f := fun r : ℝ => if r ∈ Set.Ioc (0 : ℝ) 1 then ray F (mask S) e.val r else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := f) (fun r => ?_)
      ((ae_restrict_iff' hmeas).mpr (.of_forall fun u hu => ?_))
    · apply ContinuousOn.aestronglyMeasurable _ hmeas
      unfold f
      split
      · rename_i hr
        refine ((hc r hr.1 hr.2).comp (continuous_rescale (mask S ∘ e.val.succAbove) r).continuousOn
          ?_).const_smul (∏ i, factor (mask S ∘ e.val.succAbove) r i)
        intro v hv j hj
        have hf : factor (mask S ∘ e.val.succAbove) r j ≤ 1 := by
          unfold factor
          split; exacts [hr.2, le_rfl]
        exact ⟨mul_pos (factor_pos _ hr.1 j) (hv j hj).1,
          (mul_le_of_le_one_left (hv j hj).1.le hf).trans (hv j hj).2⟩
      · exact continuousOn_const
    · refine (hp u hu).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      simp only [f, ite_eq_left hr]
  · apply le_of_tendsto (hp u hu).norm
    have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r < u j :=
      eventually_all.mpr fun j => by
        filter_upwards [Ioo_mem_nhdsGT (hu j (Set.mem_univ _)).1] with r hr using hr.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hall] with r hr hr'
    let x := fun i => if i ∈ S then (0 : ℝ) else r
    have hv : Valid 1 x (fun _ => 1) := by
      intro i
      unfold x
      split
      · exact ⟨le_rfl,one_pos,le_rfl⟩
      · exact ⟨hr.1.le,hr.2,le_rfl⟩
    have hx : zeros x = S := by
      ext i
      by_cases h : i ∈ S <;> simp [mem_zeros,x,h,hr.1.ne']
    rw [ray_mask e F hx]
    refine hb _ _ hv hx r hr.1 hr.2.le (fun i hi => by simp [x,hi]) u ?_
    intro j hj
    have h := hu j hj
    simp only [shrink, Function.comp_apply, ite_self]
    unfold x
    split
    · exact h
    · exact ⟨hr' j,h.2⟩

namespace Graph

variable (G : Graph (n + 1) (m + 1))

theorem integrableOn_corner_limit (hg : G.Connected) (hd : 0 < H + T)
    (hs : G.MaximalTight H T S) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    {i : Fin (m + 1)} (hi : i ∉ S) (e : ↥S) {p : (Fin m → ℝ) → ℂ}
    (hp : ∀ u ∈ cube (Fin m) 1, Tendsto
      (fun r => ray (face ((G.omegaD T lam z q).onSide i 1)) (mask S) e.val r u)
      (𝓝[>] 0) (𝓝 (p u))) :
    IntegrableOn p (cube _ 1) :=
  BoxTrace.integrableOn_ray_limit _ e (G.corner_markedBound hg hs.1 lam z q i)
    (G.corner_exterior_bound hg hd hs lam z q hi e)
    (fun _ hr _ => G.continuousOn_corner hg T lam z q i e.val hr) hp


/-- The only local input is the value of each pointwise limit on the
unit cube. The upper mark is exterior and the lower mark is interior. -/
def CornerLimits (T : ℕ) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (S : Finset (Fin (m + 1)))
    (p : Fin (m + 1) → Fin (m + 1) → (Fin m → ℝ) → ℂ) : Prop :=
  ∀ i ∈ Sᶜ, ∀ e ∈ S, ∀ u ∈ cube (Fin m) 1,
    Tendsto (fun r => ray (face ((G.omegaD T lam z q).onSide i 1)) (mask S) e r u)
      (𝓝[>] 0) (𝓝 (p i e u))

noncomputable def cornerIntegral (S : Finset (Fin (m + 1)))
    (p : Fin (m + 1) → Fin (m + 1) → (Fin m → ℝ) → ℂ) : ℂ :=
  ∑ i ∈ Sᶜ, ∑ e ∈ S, ∫ u in cube _ 1, p i e u

theorem isCornerContribution_of_limits (hg : G.Connected) (hd : 0 < H + T)
    (hs : G.MaximalTight H T S) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (p : Fin (m + 1) → Fin (m + 1) → (Fin m → ℝ) → ℂ)
    (hp : G.CornerLimits T lam z q S p) :
    G.IsCornerContribution T lam z q S (cornerIntegral S p) := by
  have hint (i) (hi : i ∈ Sᶜ) (e : ↥S) : IntegrableOn (p i e) (cube _ 1) :=
    G.integrableOn_corner_limit hg hd hs lam z q (Finset.mem_compl.mp hi) e
      (hp i hi e e.prop)
  refine ⟨fun i => rayDensity (fun e : ↥S => p i e), ?_, ?_⟩
  · intro i hi
    refine ⟨(rayDensity_cube (p := fun e : ↥S => p i e) (hint i hi)).1, ?_⟩
    intro a b hv ha
    have hsub (e) : ratios a b e ⊆ cube (Fin m) 1 := by
      simpa only [max_self] using ratios_subset hv e
    refine ⟨p i, ?_, ?_⟩
    · intro e he u hu
      simp_rw [← ray_mask (⟨e,he⟩ : ↥S) _ ha]
      exact hp i hi e he u (hsub _ hu)
    rw [mass_rayDensity ha (fun e => (hint i hi e).mono_set (hsub e)),
      ← Finset.sum_attach, Finset.attach_eq_univ]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [(rayDensity_cube (p := fun e : ↥S => p i e) (hint i hi)).2,
      ← Finset.sum_attach S, Finset.attach_eq_univ]

/-- The integral of the pointwise limits, summed over all Laman pairs,
vanishes. The formula identifying each term with an insertion is separate. -/
theorem quadratic_of_pointwise (hg : G.Connected) (hs : G.Sparse H T) (hd : 0 < H + T)
    (ht : G.tau H T Finset.univ = 1) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (p : Finset (Fin (n + 1)) → Fin (m + 1) → Fin (m + 1) → (Fin m → ℝ) → ℂ)
    (hp : ∀ C ∈ G.properLamanSets H T, (G.contract C).Laman H T →
      G.CornerLimits T lam z q (G.edgeSet C) (p C)) :
    ∑ C ∈ G.maximalLamanSets H T, cornerIntegral (G.edgeSet C) (p C) = 0 := by
  refine G.quadratic_of_laman_rays hg hs hd ht lam z q _ ?_
  intro C hC hq
  have hb := G.contract_mem_blocks hg hd hC hq.2
  exact G.isCornerContribution_of_limits hg hd ((G.mem_properBlocks _).mp hb).2
    lam z q (p C) (hp C hC hq)

end Graph

end HTProof

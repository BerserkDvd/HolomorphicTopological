module

public import HTProof.Analysis.BoxSlices

/-!
# Densities given by integrals of pointwise limits

Integrate out the inner ratios of each marked face. On an exterior
box the mass of this density is the sum of the integrals over the
corresponding ratio boxes. On the entire cube it is the sum of full
cube integrals, with no dependence on a choice of exterior box.
-/

@[expose] public section

namespace HTProof.BoxTrace

open MeasureTheory Filter Topology

variable {m : ℕ} {S : Finset (Fin (m + 1))} (e : ↥S)

theorem joinTimes_cube :
    joinTimes e ⁻¹' cube (Fin m) 1 = cube (↥(Sᶜ)) 1 ×ˢ cube (↥(S.erase e.val)) 1 := by
  ext ⟨t,u⟩
  simp only [Set.mem_preimage, Set.mem_prod, cube, region, Set.mem_pi, Set.mem_univ,
    true_implies, Pi.zero_apply, joinTimes_apply]
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨l,hl⟩ := (splitIndex_bijective e).2 (.inl j)
      simpa [hl] using h l
    · intro j
      obtain ⟨l,hl⟩ := (splitIndex_bijective e).2 (.inr j)
      simpa [hl] using h l
  · rintro ⟨ht,hu⟩ l
    rcases splitIndex e l with j | j
    · exact ht j
    · exact hu j

noncomputable def integrateRatios (p : (Fin m → ℝ) → ℂ) : Density S :=
  fun t => ∫ u in cube (↥(S.erase e.val)) 1, p (joinTimes e (t,u))

theorem integrateRatios_eq {p : (Fin m → ℝ) → ℂ} {U : Set (Fin m → ℝ)}
    {V : Set (↥(Sᶜ) → ℝ)} (hi : IntegrableOn p U)
    (h : joinTimes e ⁻¹' U = V ×ˢ cube (↥(S.erase e.val)) 1) :
    IntegrableOn (integrateRatios e p) V ∧
      (∫ t in V, integrateRatios e p t) = ∫ u in U, p u := by
  have hp := ((joinTimes_preserving e).integrableOn_comp_preimage
    (joinTimes e).measurableEmbedding).mpr hi
  have he := (joinTimes_preserving e).setIntegral_preimage_emb
    (joinTimes e).measurableEmbedding p U
  rw [h] at hp he
  have hp' : Integrable (p ∘ joinTimes e)
      ((volume.restrict V).prod (volume.restrict (cube (↥(S.erase e.val)) 1))) := by
    rw [Measure.prod_restrict]
    exact hp
  have hprod := integral_prod _ hp'
  rw [Measure.prod_restrict] at hprod
  exact ⟨hp'.integral_prod_left, hprod.symm.trans he⟩

noncomputable def rayDensity (p : ↥S → (Fin m → ℝ) → ℂ) : Density S :=
  fun t => ∑ e : ↥S, integrateRatios e (p e) t

theorem rayDensity_cube {p : ↥S → (Fin m → ℝ) → ℂ}
    (hi : ∀ e, IntegrableOn (p e) (cube _ 1)) :
    IntegrableOn (rayDensity p) (cube _ 1) ∧
      (∫ t in cube _ 1, rayDensity p t) = ∑ e : ↥S, ∫ u in cube _ 1, p e u := by
  have h (e) := integrateRatios_eq e (hi e) (joinTimes_cube e)
  refine ⟨integrable_finsetSum _ (fun e _ => (h e).1), ?_⟩
  unfold rayDensity
  rw [integral_finsetSum _ (fun e _ => (h e).1)]
  exact Finset.sum_congr rfl fun e _ => (h e).2

theorem mass_rayDensity {p : ↥S → (Fin m → ℝ) → ℂ} {x y : Fin (m + 1) → ℝ}
    (hx : zeros x = S) (hi : ∀ e, IntegrableOn (p e) (ratios x y e.val)) :
    mass S (rayDensity p) x y = ∑ e : ↥S, ∫ u in ratios x y e.val, p e u := by
  have h (e) := integrateRatios_eq e (hi e) (joinTimes_preimage e hx)
  unfold exterior at h
  rw [mass, ite_eq_left (show S ⊆ zeros x by rw [hx])]
  unfold rayDensity
  rw [integral_finsetSum _ (fun e _ => (h e).1)]
  exact Finset.sum_congr rfl fun e _ => (h e).2

end HTProof.BoxTrace

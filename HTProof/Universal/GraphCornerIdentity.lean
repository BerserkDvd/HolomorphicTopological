module

public import HTProof.Universal.GraphCornerVanish

/-!
# A quadratic relation for the local traces

Layer U, statement U7. A density on each open collision stratum
is determined locally by shrinking boxes in just the normal times.
For any such integrable densities the sum of the integrals vanishes.
Only proper collisions excluding the upper edge require a local
calculation. Identification with the products of weights is separate.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace Function

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

theorem corner_defect_zero (hg : G.Connected) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (h : Valid 1 a b) (hz : zeros a = ∅) :
    defect (face ((G.omegaD T lam z q).onSide i 1)) 0 a b = 0 := by
  have hp (t) (ht : t ∈ Set.Icc a b) (j) : 0 < update t i 1 j := by
    by_cases hj : j = i
    · subst j
      simp
    rw [update_of_ne hj]
    refine lt_of_lt_of_le ((h j).1.lt_of_ne fun he => ?_) (ht.1 j)
    have := (mem_zeros j).mpr he.symm
    simp [hz] at this
  refine defect_interior _ (fun t ht => Form.diffAt_onSide i 1
    (G.omegaD_diffAt T hg lam z q (hp t ht))) ?_ continuousOn_const h hz
  intro t ht
  rw [Form.d_onSide i 1 (G.omegaD_diffAt T hg lam z q (hp t ht))]
  rw [show coordFrame (Fin (m + 1)) = timeFrame (m + 1) from rfl,
    G.omegaD_closed T hg lam z q (hp t ht), mul_zero, neg_zero, map_zero]
  rfl

theorem corner_defect_eq (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1))
    (f : ∀ S : Finset (Fin (m + 1)), Density S)
    (hi : ∀ S, IntegrableOn (f S) (cube _ 1)) (h0 : f ∅ = 0)
    (hu : ∀ S, i ∈ S → f S = 0)
    (ht : ∀ a b, Valid 1 a b → (zeros a).Nonempty → i ∉ zeros a →
      Tendsto (BoxTrace.inner (face ((G.omegaD T lam z q).onSide i 1)) a b) (𝓝[>] 0)
        (𝓝 (mass (zeros a) (f (zeros a)) a b))) :
    (∑ j, (G.omegaD T lam z q).corner 0 1 1 i j) =
      ∑ S, ∫ t in cube _ 1, f S t := by
  let w := (G.omegaD T lam z q).onSide i 1
  have hF := G.corner_faceIntegrable hg hs lam z q i
  have hZ : IntegrableOn (0 : (Fin (m + 1) → ℝ) → ℂ) (cube _ 1) := integrableOn_zero
  have hv : Valid 1 (0 : Fin (m + 1) → ℝ) (fun _ => 1) := fun _ => ⟨le_rfl,one_pos,le_rfl⟩
  have ha : defect (face w) 0 0 (fun _ => 1) = total f 0 (fun _ => 1) := by
    refine eq_total hi (defect_splits hF hZ) (G.corner_defect_zero hg T lam z q i) h0 ?_ hv
    intro a b hab hn
    refine tendsto_defect hF hZ hab hn ?_
    by_cases h : i ∈ zeros a
    · rw [hu _ h, mass, ite_eq_left (Finset.Subset.refl _)]
      simp only [Pi.zero_apply, integral_zero]
      exact G.tendsto_inner_of_upper_mem hg hs lam z q i hab h
    exact ht a b hab hn h
  have hz : zeros (0 : Fin (m + 1) → ℝ) = Finset.univ := by ext; simp
  simp only [defect, side, Pi.zero_apply, one_pos, lt_self_iff_false, ↓reduceIte, sub_zero,
    integral_zero, integral_region_eq, total, mass, hz, Finset.subset_univ, cube, w,
    Form.corner, face, Function.comp_def] at ha ⊢
  exact ha

/-- The sum over the upper marks and the collision strata is zero.
No uniform asymptotics at intersections of strata are assumed. -/
theorem quadratic_of_corner_traces (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H)
    (f : Fin (m + 1) → ∀ S : Finset (Fin (m + 1)), Density S)
    (hi : ∀ i S, IntegrableOn (f i S) (cube _ 1)) (h0 : ∀ i, f i ∅ = 0)
    (hu : ∀ i S, i ∈ S → f i S = 0)
    (ht : ∀ i a b, Valid 1 a b → (zeros a).Nonempty → i ∉ zeros a →
      Tendsto (BoxTrace.inner (face ((G.omegaD T lam z q).onSide i 1)) a b) (𝓝[>] 0)
        (𝓝 (mass (zeros a) (f i (zeros a)) a b))) :
    ∑ S, ∑ i, ∫ t in cube _ 1, f i S t = 0 := by
  rw [Finset.sum_comm, ← (G.omegaD T lam z q).sum_corner_upper 0 1]
  exact Finset.sum_congr rfl fun i _ =>
    (G.corner_defect_eq hg hs lam z q i (f i) (hi i) (h0 i) (hu i) (ht i)).symm

end HTProof.Graph

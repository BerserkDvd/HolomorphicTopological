module

public import HTProof.Universal.GraphCollisionRay
public import HTProof.Universal.GraphCornerIdentity

/-!
# Rescaling the lower times of a mixed corner

Layer U, statement U7. The lower mark removes a time differential.
Its square-root gain gives the same integrable domination as in U8(d),
also when the frozen upper coordinate is a dummy integration variable.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace Function Grassmann

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

theorem θ_mul_monomial_of_mem {K : Finset (Fin m)} {e : Fin m} (he : e ∈ K) :
    θ e * monomial K = 0 := by
  rw [monomial_eq_prod_θ K rfl]
  refine mul_list_prod_eq_zero _ ?_ ?_
  · intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨Pi.single _ 1, rfl⟩
  obtain ⟨j,hj⟩ := (K.orderIsoOfFin rfl).surjective ⟨e,he⟩
  exact List.mem_ofFn.mpr ⟨j, congrArg θ (congrArg Subtype.val hj)⟩

theorem missingWeight_le_sqrt {K : Finset (Fin m)} {t : Fin m → ℝ} (ht : t ∈ timeCube m)
    {e : Fin m} (he : e ∉ K) : missingWeight K t ≤ Real.sqrt (t e) := by
  unfold missingWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), ite_eq_right he]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => by split <;> positivity) (fun i _ => ?_))
  split
  · exact le_rfl
  · simpa using Real.sqrt_le_sqrt (ht i (Set.mem_univ _)).2

theorem marked_linear_gap (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1))
    (L : Grassmann (Fin (m + 1)) →ₗ[ℂ] ℂ)
    (hl : ∀ K, e ∈ K → L (monomial K) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1),
      ∀ σ : Equiv.Perm (Fin (m + 1)), Monotone (t ∘ σ) → ∀ b l,
      (G.permEdges σ).RankGap (H + T) (σ.symm b) l → ∀ j,
      ‖L (G.omegaD T lam z q t)‖ * (∏ k, t k) * (Real.sqrt (t (σ l)) / Real.sqrt (t b)) ≤
        C * (Real.sqrt (t j) * Real.sqrt (t e)) := by
  choose A hA h using G.missing_coeff_gap hg hs lam z q
  refine ⟨∑ K, A K * ‖L (monomial K)‖,
    Finset.sum_nonneg fun K _ => mul_nonneg (hA K) (norm_nonneg _), fun t ht σ hm b l hgap j => ?_⟩
  rw [Form.eq_sum_coeff (G.omegaD T lam z q) t, map_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (Finset.prod_nonneg fun i _ => (ht i (Set.mem_univ _)).1.le)) (by positivity)).trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun K _ => ?_
  by_cases he : e ∈ K
  · simp [hl K he]
  rw [map_smul, norm_smul, mul_right_comm _ ‖L (monomial K)‖,
    mul_right_comm _ ‖L (monomial K)‖, mul_right_comm (A K)]
  exact mul_le_mul_of_nonneg_right ((h K t ht σ hm b l hgap j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (missingWeight_le_sqrt ht he) (Real.sqrt_nonneg _)) (hA K))) (norm_nonneg _)

theorem marked_linear_bound (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1))
    (L : Grassmann (Fin (m + 1)) →ₗ[ℂ] ℂ)
    (hl : ∀ K, e ∈ K → L (monomial K) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1), ∀ j,
      ‖L (G.omegaD T lam z q t)‖ * ∏ k, t k ≤
        C * (Real.sqrt (t j) * Real.sqrt (t e)) := by
  obtain ⟨C,hC,h⟩ := G.marked_linear_gap hg hs lam z q e L hl
  refine ⟨C,hC,fun t ht j => ?_⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨σ,hm,_⟩ := exists_sort_last t l (fun e => hl e (Finset.mem_univ _))
  have hb := h t ht σ hm e (σ.symm e) (fun _ h₁ h₂ => by omega) j
  rwa [σ.apply_symm_apply, div_self (Real.sqrt_pos.mpr (ht e (Set.mem_univ _)).1).ne',
    mul_one] at hb

theorem prod_freeze (t : Fin m → ℝ) (i : Fin m) :
    (∏ k, update t i 1 k) * t i = ∏ k, t k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, one_mul, mul_comm,
    ← Finset.mul_prod_erase _ t (Finset.mem_univ i)]
  exact congrArg (t i * ·) (Finset.prod_congr rfl fun j hj =>
    update_of_ne (Finset.mem_erase.mp hj).1 _ _)

theorem sqrt_freeze {t : Fin m → ℝ} (ht : t ∈ timeCube m) (i j : Fin m) :
    Real.sqrt (update t i 1 j) * t i ≤ Real.sqrt (t j) := by
  obtain ⟨h0,h1⟩ := ht i (Set.mem_univ _)
  obtain rfl | h := eq_or_ne j i
  · rw [update_self, Real.sqrt_one, one_mul]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  rw [update_of_ne h]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1

noncomputable def cornerCoeff (i e : Fin (m + 1)) : Grassmann (Fin (m + 1)) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (θ e) ∘ₗ LinearMap.mulLeft ℂ (θ i)

theorem cornerCoeff_apply (i e : Fin (m + 1)) (w : Grassmann (Fin (m + 1))) :
    cornerCoeff i e w = -coeff Finset.univ (θ i * (θ e * w)) := by
  change coeff _ (θ e * (θ i * w)) = _
  rw [← mul_assoc, θ_mul_θ_comm, neg_mul, mul_assoc, map_neg]

theorem cornerCoeff_monomial (i e : Fin (m + 1)) (K : Finset (Fin (m + 1)))
    (hK : e ∈ K) : cornerCoeff i e (monomial K) = 0 := by
  rw [cornerCoeff_apply, θ_mul_monomial_of_mem hK, mul_zero, map_zero, neg_zero]

theorem corner_markedBound (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i : Fin (m + 1)) :
    MarkedBound (face ((G.omegaD T lam z q).onSide i 1)) 1 := by
  intro e
  obtain rfl | he := eq_or_ne e i
  · exact ⟨0, le_rfl, fun _ _ _ _ _ _ => by
      simp [face, Form.onSide, ← mul_assoc, θ_mul_self]⟩
  obtain ⟨C,hC,hb⟩ := G.marked_linear_bound hg hs lam z q e (cornerCoeff i e)
    (cornerCoeff_monomial i e)
  refine ⟨C,hC,fun c hc hc1 u hu j => ?_⟩
  let t := e.insertNth (α := fun _ => ℝ) c u
  have ht : t ∈ timeCube (m + 1) := by
    intro l _
    obtain rfl | h := eq_or_ne l e
    · simpa [t] using And.intro hc hc1
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq h
    simpa only [t, Pi.zero_apply, Fin.insertNth_apply_succAbove] using hu v (Set.mem_univ _)
  have hu' : update t i 1 ∈ timeCube (m + 1) := by
    intro l _
    obtain rfl | h := eq_or_ne l i
    · simp
    rw [update_of_ne h]
    exact ht l (Set.mem_univ _)
  have h := mul_le_mul_of_nonneg_right (hb _ hu' j) (ht i (Set.mem_univ _)).1.le
  rw [mul_assoc, prod_freeze, update_of_ne he, mul_assoc C, mul_right_comm _ _ (t i)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sqrt_freeze ht i j) (Real.sqrt_nonneg _)) hC)
  rw [Fin.prod_univ_succAbove _ e] at h'
  simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h'
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hc)
  rw [mul_assoc _ (Real.sqrt c) (Real.sqrt c), Real.mul_self_sqrt hc.le,
    mul_assoc, mul_comm _ c, mul_assoc C]
  exact h'

theorem continuousOn_corner (hg : G.Connected) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (i e : Fin (m + 1)) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (face ((G.omegaD T lam z q).onSide i 1) e c) (cube (Fin m) 1) := by
  intro u hu
  have hi : Continuous fun u : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) e c u :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const continuous_id
  have ht : ∀ l, 0 < update (e.insertNth (α := fun _ => ℝ) c u) i 1 l := by
    intro l
    obtain rfl | h := eq_or_ne l i
    · simp
    rw [update_of_ne h]
    exact insertNth_pos e hc (fun j => (hu j (Set.mem_univ _)).1) l
  have h := (Form.diffAt_onSide i 1 (G.omegaD_diffAt T hg lam z q ht)
    (Finset.univ.erase e)).continuousAt
  unfold face
  simp only [Grassmann.coeff_univ_θ_mul_eq]
  exact ((h.comp (x := u) hi.continuousAt).const_mul _).continuousWithinAt

/-- Pointwise limits at fixed ratios and their integrals suffice.
The upper mark is exterior, and all exterior times are bounded below. -/
theorem quadratic_of_corner_rays (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H)
    (f : Fin (m + 1) → ∀ S : Finset (Fin (m + 1)), Density S)
    (hi : ∀ i S, IntegrableOn (f i S) (cube _ 1)) (h0 : ∀ i, f i ∅ = 0)
    (hu : ∀ i S, i ∈ S → f i S = 0)
    (ht : ∀ i a b, Valid 1 a b → (zeros a).Nonempty → i ∉ zeros a →
      ∃ p : Fin (m + 1) → (Fin m → ℝ) → ℂ,
        (∀ e ∈ zeros a, ∀ u ∈ ratios a b e,
          Tendsto (fun r => ray (face ((G.omegaD T lam z q).onSide i 1)) a e r u)
            (𝓝[>] 0) (𝓝 (p e u))) ∧
        ∑ e ∈ zeros a, ∫ u in ratios a b e, p e u = mass (zeros a) (f i (zeros a)) a b) :
    ∑ S, ∑ i, ∫ t in cube _ 1, f i S t = 0 := by
  refine G.quadratic_of_corner_traces hg hs lam z q f hi h0 hu ?_
  intro i a b hv hn he
  obtain ⟨p,hp,h⟩ := ht i a b hv hn he
  rw [← h]
  exact BoxTrace.tendsto_inner_of_ray _ (G.corner_markedBound hg hs lam z q i)
    (fun e _ hr _ => G.continuousOn_corner hg T lam z q i e hr) one_pos hv p hp

end HTProof.Graph

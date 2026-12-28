module

public import HTProof.Universal.GraphIEdges
public import HTProof.Universal.GraphTestIntegrable
public import HTProof.Universal.GraphContract
public import HTProof.Analysis.BoxCorners
public import HTProof.Universal.GraphInteriorFace

/-!
# All time coefficients on the unit cube

Layer U, statement U7. In a lower-dimensional coefficient some
differentials of time are missing. Multiplying by all the times
restores two units per missing differential in the exponent of
the square root, while the rank bound only loses one. This gives
integrability on every fixed positive face of every codimension.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Grassmann

variable {n m H T k : ℕ}

private theorem full_prefix (G : Graph (n + 1) m) (K : Finset (Fin m))
    (D : Finset (Slot m H T)) (hD : G.slotConst (coeff K ∘ₗ fibreMap n m H T) D ≠ 0)
    (N : ℕ) (hNm : N ≤ m) (b : ℕ)
    (hr : (H + T) * N + b ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N) :
    (b : ℤ) ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin m => j.val < N),
      (G.edgeExp Finset.univ D i - if i ∈ K then 0 else 1) := by
  let F := Finset.univ.filter (fun j : Fin m => j.val < N)
  have h := G.sum_edgeExp_lower _ K D hD N hNm fun e _ => by
    by_contra he
    exact hD (G.slotConst_eq_zero_of_card K D e he)
  have hr' : ((H : ℤ) + T) * N + b ≤
      ((H : ℤ) + T) * (G.tree.filter fun j => j.val < N).card + N := by
    exact_mod_cast hr
  have hF : F.card = N := by simp [F, Fin.card_filter_val_lt, min_eq_right hNm]
  have hK : ((F ∩ K).card : ℤ) ≤ N := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hF.le
  have heq : ∑ i ∈ F, G.edgeExp Finset.univ D i =
      (∑ i ∈ F, G.edgeExp K D i) + 2 * N - 2 * (F ∩ K).card := by
    have hsum : (∑ i ∈ F, if i ∈ K then (2 : ℤ) else 0) = (F ∩ K).card * (2 : ℤ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [edgeExp, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, hsum,
      Finset.sum_const, nsmul_eq_mul, hF]
    ring
  have hn : (∑ i ∈ F, if i ∈ K then (0 : ℤ) else 1) =
      (N : ℤ) - (F ∩ K).card := by
    have he (i) : (if i ∈ K then (0 : ℤ) else 1) = 1 - (if i ∈ K then 1 else 0) := by
      split <;> simp
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp [hF]
  rw [Finset.sum_sub_distrib, heq, hn]
  dsimp only [F] at *
  linarith

variable (G : Graph (n + 1) (m + 1))

noncomputable def missingWeight (K : Finset (Fin m)) (t : Fin m → ℝ) :=
  ∏ i, if i ∈ K then 1 else Real.sqrt (t i)

private theorem gap_prefix (K : Finset (Fin (m + 1))) (D : Finset (Slot (m + 1) H T))
    (hD : G.slotConst (coeff K ∘ₗ fibreMap n (m + 1) H T) D ≠ 0)
    (e j : Fin (m + 1)) (hj : G.RankGap (H + T) e j) (N : ℕ) (hN : N ≤ m + 1)
    (hr : (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun l => l.val < N).card + N) :
    1 ≤ ∑ i ∈ Finset.univ.filter (fun l : Fin (m + 1) => l.val < N),
      (G.edgeExp Finset.univ D i - (if i ∈ K then 0 else 1) +
        ((if i = j then 1 else 0) - if i = e then 1 else 0)) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib _ (fun i => if i = e then (1 : ℤ) else 0),
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := G.full_prefix K D hD N hN 1 hr
  by_cases h' : e.val < N ∧ N ≤ j.val
  · have h2 := G.full_prefix K D hD N hN 2 (hj N h'.1 h'.2)
    rw [ite_eq_right (not_lt.mpr h'.2), ite_eq_left h'.1]
    omega
  split <;> split <;> omega

theorem all_sector_bound (hg : G.Connected)
    (hr : ∀ N : ℕ, 1 ≤ N → N ≤ m + 1 →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (K : Finset (Fin (m + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e j, G.RankGap (H + T) e j →
      ∀ t : Fin (m + 1) → ℝ, (∀ i, 0 < t i) → Monotone t →
      t (Fin.last m) ≤ 1 →
      ‖coeff K (G.omegaD T lam z q t)‖ * (∏ i, t i) * (Real.sqrt (t j) / Real.sqrt (t e)) ≤
        C * (Real.sqrt (t 0) * missingWeight K t) := by
  obtain ⟨A,hA0,hAz,hA⟩ := G.exists_norm_coeff_omegaD_le (T := T) hg K lam z q
  refine ⟨∑ D, A D, Finset.sum_nonneg fun D _ => hA0 D, fun e j hj t ht hm hlast => ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hA t ht) (Finset.prod_nonneg fun i _ => (ht i).le)) (by positivity)).trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hD : G.slotConst (coeff K ∘ₗ fibreMap n (m + 1) H T) D = 0
  · simp [hAz D hD]
  rw [mul_assoc (A D), mul_assoc (A D)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (G.monomial_le _ D ht) (by positivity)).trans ?_) (hA0 D)
  have hx := prod_zpow_le_of_partial_sums_le (fun i => Real.sqrt (t i))
    (fun i => Real.sqrt_pos.mpr (ht i)) (fun _ _ h => Real.sqrt_le_sqrt (hm h))
    (by simpa using Real.sqrt_le_sqrt hlast) _
    (fun N h1 hN => G.gap_prefix K D hD e j hj N hN (hr N h1 hN))
  simp only [zpow_add₀ (Real.sqrt_pos.mpr (ht _)).ne',
    zpow_sub₀ (Real.sqrt_pos.mpr (ht _)).ne', Finset.prod_mul_distrib,
    Finset.prod_div_distrib] at hx
  simp [Finset.prod_ite_eq'] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (show 0 ≤ missingWeight K t from Finset.prod_nonneg fun i _ => by
      split <;> positivity))
  rw [mul_right_comm _ _ (missingWeight K t)]
  have hp : 0 < missingWeight K t :=
    Finset.prod_pos fun i _ => by split; exacts [one_pos, Real.sqrt_pos.mpr (ht i)]
  unfold missingWeight at hp ⊢
  rw [div_mul_cancel₀ _ hp.ne']

theorem missing_coeff_gap (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (K : Finset (Fin (m + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1),
      ∀ σ : Equiv.Perm (Fin (m + 1)), Monotone (t ∘ σ) → ∀ e j,
      (G.permEdges σ).RankGap (H + T) (σ.symm e) j → ∀ i,
      ‖coeff K (G.omegaD T lam z q t)‖ * (∏ l, t l) *
        (Real.sqrt (t (σ j)) / Real.sqrt (t e)) ≤
        C * (Real.sqrt (t i) * missingWeight K t) := by
  classical
  let J := fun σ : Equiv.Perm (Fin (m + 1)) => K.map σ.symm.toEmbedding
  choose A hA0 hA using fun σ : Equiv.Perm (Fin (m + 1)) =>
    (G.permEdges σ).all_sector_bound (hg.permEdges σ)
      (G.rank_permEdges_of_tau_nonneg hs σ) lam (z ∘ σ) (Prod.map σ.symm id ∘ q) (J σ)
  choose c hc using fun σ : Equiv.Perm (Fin (m + 1)) =>
    Grassmann.exists_coeff_map_perm σ (J σ)
  let B := fun σ => ‖c σ‖ * A σ
  have hB (σ) : 0 ≤ B σ := mul_nonneg (norm_nonneg _) (hA0 σ)
  have h0 := Finset.sum_nonneg (s := Finset.univ) (fun σ _ => hB σ)
  refine ⟨∑ σ, B σ, h0, fun t ht => ?_⟩
  have hp (i) := (ht i (Set.mem_univ _)).1
  intro σ hm e j hj i
  have hsec := hA σ _ _ hj (t ∘ σ) (fun e => hp _) hm (ht _ (Set.mem_univ _)).2
  have hperm := G.omegaD_permEdges T hg σ lam z (Prod.map σ.symm id ∘ q)
    (t := t ∘ σ) (fun e => hp _)
  have hfun : (fun e => (t ∘ σ) (σ.symm e)) = t := funext fun e => by simp
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun i => Prod.ext (σ.apply_symm_apply _) rfl
  rw [hfun, hq] at hperm
  have hK : (J σ).map σ.toEmbedding = K := by
    ext v
    simp [J]
  have hnorm : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)‖ = 1 := by
    rw [norm_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hperm, map_smul, norm_smul, hnorm, one_mul, show (∏ i, (t ∘ σ) i) = ∏ i, t i from Equiv.prod_comp σ t] at hsec
  have hw : missingWeight (J σ) (t ∘ σ) = missingWeight K t := by
    unfold missingWeight
    conv_rhs => rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [J]
  simp only [hw, Function.comp_apply, Equiv.apply_symm_apply] at hsec
  have hi : (t ∘ σ) 0 ≤ t i := by
    simpa using hm (show (0 : Fin (m + 1)) ≤ σ.symm i from Fin.zero_le _)
  have he := hc σ (G.omegaD T lam z q t)
  rw [hK] at he
  rw [he, norm_mul, mul_assoc ‖c σ‖, mul_assoc ‖c σ‖]
  refine (mul_le_mul_of_nonneg_left hsec (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  have hpos : 0 ≤ missingWeight K t :=
    Finset.prod_nonneg fun j _ => by split <;> positivity
  exact mul_le_mul (Finset.single_le_sum (fun e _ => hB e) (Finset.mem_univ σ))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) hpos)
    (mul_nonneg (Real.sqrt_nonneg _) hpos) h0

theorem missing_coeff_bound (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (K : Finset (Fin (m + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1), ∀ i,
      ‖coeff K (G.omegaD T lam z q t)‖ * ∏ j, t j ≤
        C * (Real.sqrt (t i) * missingWeight K t) := by
  obtain ⟨C,hC,h⟩ := G.missing_coeff_gap hg hs lam z q K
  refine ⟨C,hC,fun t ht i => ?_⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨σ,hm,_⟩ := exists_sort_last t l (fun e => hl e (Finset.mem_univ _))
  have hb := h t ht σ hm i (σ.symm i) (fun _ h₁ h₂ => by omega) i
  rwa [σ.apply_symm_apply, div_self (Real.sqrt_pos.mpr (ht i (Set.mem_univ _)).1).ne',
    mul_one] at hb

theorem missingWeight_le_one {K : Finset (Fin m)} {t : Fin m → ℝ} (ht : t ∈ timeCube m) :
    missingWeight K t ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  · exact le_rfl
  · simpa using Real.sqrt_le_sqrt (ht i (Set.mem_univ _)).2

theorem all_coeff_bound (hg : G.Connected) (hs : G.Sparse H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (K : Finset (Fin (m + 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m + 1),
      ‖coeff K (G.omegaD T lam z q t)‖ ≤
        C * ∏ i, t i ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  obtain ⟨C,hC,h⟩ := G.missing_coeff_bound hg hs lam z q K
  refine ⟨C,hC,fun t ht => le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) hC _
    (fun i => (ht i (Set.mem_univ _)).1) fun i => (h t ht i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (missingWeight_le_one ht)) hC

end HTProof.Graph

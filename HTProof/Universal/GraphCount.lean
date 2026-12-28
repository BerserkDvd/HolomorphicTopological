module

public import HTProof.Universal.GraphTerms
public import HTProof.Analysis.Abel

/-!
# Counting the powers of the Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

For a set `D` of slots whose constant does not vanish, the monomial of `D` in the bound of a
coefficient of `∂_z^q ω_Γ` is at most a product of integer powers of the square roots of the times
(`Graph.monomial_le`), and the sum of the exponents over the first `N` edges is at least one
when the first `N` edges satisfy the rank inequality `(d - 1) N + 1 ≤ d r_N`, where `r_N` is
the number of edges of the greedy spanning tree among them (`Graph.one_le_sum_edgeExp`).

`Graph.sector_bound`: for a connected graph whose heads satisfy the rank inequality, on the
sector where the times increase with the edges and the last time is one, the coefficient of
the differentials of all the other times, multiplied by these times, is at most a constant
times the square root of the smallest time.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The exponent of `√t` of a slot in the monomial of a set `D` of slots. -/
def slotExp (D : Finset (Slot m H T)) (i : Slot m H T) : ℤ :=
  if i ∈ D then -2 else
    match i.2 with
    | Sum.inl _ => -2
    | Sum.inr _ => -1

/-- The exponent of `√t_e` in the monomial of a set `D` of slots for the coefficient of
`dt_K`, after multiplication by the times of the edges of `K`. -/
noncomputable def Graph.edgeExp (G : Graph (n + 1) m) (K : Finset (Fin m))
    (D : Finset (Slot m H T)) (e : Fin m) : ℤ :=
  (∑ c, slotExp D (e, c)) + (if e ∈ G.tree then ((2 * H + T : ℕ) : ℤ) else 0)
    + (if e ∈ K then 2 else 0)

/-- The factor of a slot is at most the power of `√t` with its exponent. -/
theorem slot_factor_le (D : Finset (Slot m H T)) (i : Slot m H T) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) :
    (if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
      ≤ Real.sqrt (t i.1) ^ slotExp D i := by
  obtain ⟨e, c⟩ := i
  have hσ2 : Real.sqrt (t e) ^ 2 = t e := Real.sq_sqrt (ht e).le
  have hinv2 : Real.sqrt (t e) ^ (-2 : ℤ) = (t e)⁻¹ := by
    rw [zpow_neg, zpow_ofNat, hσ2]
  have hinv1 : Real.sqrt (t e) ^ (-1 : ℤ) = (Real.sqrt (t e))⁻¹ := zpow_neg_one _
  cases c with
  | inl a =>
    by_cases hi : ((e, Sum.inl a) : Slot m H T) ∈ D
    · simp only [hi, ↓reduceIte, slotExp, slotNum]
      rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht e).le, hinv2]
    · simp only [hi, ↓reduceIte, slotExp, slotScale]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht e).le, hinv2]
  | inr b =>
    by_cases hi : ((e, Sum.inr b) : Slot m H T) ∈ D
    · simp only [hi, ↓reduceIte, slotExp, slotNum]
      rw [norm_neg, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht e).le,
        hinv2]
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h2]
      exact inv_anti₀ (ht e) (by linarith [ht e])
    · simp only [hi, ↓reduceIte, slotExp, slotScale]
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hinv1]

/-- **The monomial of a set of slots as a product of powers of the square roots of the
times.** -/
theorem Graph.monomial_le (G : Graph (n + 1) m) (K : Finset (Fin m))
    (D : Finset (Slot m H T)) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
        * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)) * ∏ e ∈ K, t e
      ≤ ∏ e, Real.sqrt (t e) ^ G.edgeExp K D e := by
  classical
  have hσ : ∀ e, 0 < Real.sqrt (t e) := fun e => Real.sqrt_pos.mpr (ht e)
  have h1 : (∏ i : Slot m H T, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
      ≤ ∏ i : Slot m H T, Real.sqrt (t i.1) ^ slotExp D i :=
    Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> exact norm_nonneg _)
      fun i _ => slot_factor_le D i ht
  have h2 : ∏ i : Slot m H T, Real.sqrt (t i.1) ^ slotExp D i
      = ∏ e, Real.sqrt (t e) ^ ∑ c, slotExp D (e, c) := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun e _ => prod_zpow_eq_zpow_sum _ (hσ e).ne' _
  have h3 : ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)
      = ∏ e, Real.sqrt (t e) ^ (if e ∈ G.tree then ((2 * H + T : ℕ) : ℤ) else 0) := by
    have h : ∀ e, Real.sqrt (t e) ^ (if e ∈ G.tree then ((2 * H + T : ℕ) : ℤ) else 0)
        = if e ∈ G.tree then Real.sqrt (t e) ^ (2 * H + T) else 1 := fun e => by
      split_ifs
      · exact zpow_natCast _ _
      · exact zpow_zero _
    simp only [h]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h4 : ∏ e ∈ K, t e = ∏ e, Real.sqrt (t e) ^ (if e ∈ K then (2 : ℤ) else 0) := by
    have h : ∀ e, Real.sqrt (t e) ^ (if e ∈ K then (2 : ℤ) else 0)
        = if e ∈ K then t e else 1 := fun e => by
      split_ifs
      · rw [zpow_ofNat, Real.sq_sqrt (ht e).le]
      · exact zpow_zero _
    simp only [h]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hB0 : 0 ≤ ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T) :=
    Finset.prod_nonneg fun k _ => pow_nonneg (hσ k).le _
  have hC0 : 0 ≤ ∏ e ∈ K, t e := Finset.prod_nonneg fun e _ => (ht e).le
  calc ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)) * ∏ e ∈ K, t e
      ≤ ((∏ i : Slot m H T, Real.sqrt (t i.1) ^ slotExp D i)
          * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)) * ∏ e ∈ K, t e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hB0) hC0
    _ = ∏ e, Real.sqrt (t e) ^ G.edgeExp K D e := by
        rw [h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Graph.edgeExp, zpow_add₀ (hσ e).ne', zpow_add₀ (hσ e).ne']

/-- The number of slots of `D` on an edge: the holomorphic ones and the topological ones. -/
theorem card_filter_edge (D : Finset (Slot m H T)) (e : Fin m) :
    ((D.filter fun i => i.1 = e).card : ℤ)
      = (∑ a : Fin H, if ((e, Sum.inl a) : Slot m H T) ∈ D then (1 : ℤ) else 0)
        + ∑ b : Fin T, if ((e, Sum.inr b) : Slot m H T) ∈ D then (1 : ℤ) else 0 := by
  classical
  have h1 : (D.filter fun i => i.1 = e)
      = Finset.univ.filter fun i : Slot m H T => i ∈ D ∧ i.1 = e := by
    ext i
    simp
  rw [h1, Finset.natCast_card_filter, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [Fintype.sum_sum_type]
    simp only [and_true]
  · intro e' _ he'
    simp [he']
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- **Few holomorphic slots off `D` among the first edges.** If the constant of `D` does not
vanish then, for each holomorphic coordinate, the number of the first `N` edges whose slot is
not in `D` is at most the number of edges of the greedy spanning tree among them. -/
theorem Graph.card_hol_notMem_le (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (D : Finset (Slot m H T))
    (hD : G.slotConst l D ≠ 0) (a : Fin H) (N : ℕ) :
    (Finset.univ.filter fun e : Fin m =>
        e.val < N ∧ ((e, Sum.inl a) : Slot m H T) ∉ D).card
      ≤ (G.tree.filter fun j => j.val < N).card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  apply hD
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin m), E = Finset.univ.filter fun e : Fin m =>
      e.val < N ∧ ((e, Sum.inl a) : Slot m H T) ∉ D := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Slot m H T),
      Q = E.image fun e => ((e, Sum.inl a) : Slot m H T) := ⟨_, rfl⟩
  have hcard : (Q \ D).card = E.card := by
    have hQD : Q \ D = Q := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro i hi hiD
      rw [hQ, Finset.mem_image] at hi
      obtain ⟨e, he, rfl⟩ := hi
      rw [hE, Finset.mem_filter] at he
      exact he.2.2 hiD
    rw [hQD, hQ, Finset.card_image_of_injective]
    intro e e' h
    exact (Prod.ext_iff.mp h).1
  refine G.slotConst_eq_zero_of_subspace l D (Submodule.span ℂ
    ((fun j => (G.posE j (Sum.inl a) : GraphDir n m H T → ℂ)) ''
      {j | j ∈ G.tree ∧ j.val < N})) Q ?_ ?_
  · intro i hi
    rw [hQ, Finset.mem_image] at hi
    obtain ⟨e, he, rfl⟩ := hi
    rw [hE, Finset.mem_filter] at he
    exact G.posE_mem_span (Sum.inl a) N e he.2.1
  · rw [hcard, hE]
    exact lt_of_le_of_lt (G.finrank_span_posE_le (Sum.inl a) N) hlt

/-- Prefix exponent with an arbitrary set of time differentials. Each missing time
costs one power of the square root compared with the full box. -/
theorem Graph.sum_edgeExp_lower (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (K : Finset (Fin m))
    (D : Finset (Slot m H T)) (hD : G.slotConst l D ≠ 0) (N : ℕ) (hNm : N ≤ m)
    (hcardD : ∀ e : Fin m, e.val < N →
      (D.filter fun i => i.1 = e).card = if e ∈ K then 1 else 0) :
    ((Finset.univ.filter fun e : Fin m => e.val < N) ∩ K).card +
        ((H : ℤ) + T) * ((G.tree.filter fun j => j.val < N).card - (N : ℤ))
      ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.val < N), G.edgeExp K D e := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin m), F = Finset.univ.filter fun e : Fin m => e.val < N :=
    ⟨_, rfl⟩
  have hFcard : F.card = N := by
    rw [hF, Fin.card_filter_val_lt, min_eq_right hNm]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = (G.tree.filter fun j => j.val < N).card := ⟨_, rfl⟩
  obtain ⟨hd, hhd⟩ : ∃ hd : Fin m → ℤ, hd = fun e =>
      ∑ a : Fin H, if ((e, Sum.inl a) : Slot m H T) ∈ D then (1 : ℤ) else 0 := ⟨_, rfl⟩
  have hedge : ∀ e ∈ F, G.edgeExp K D e
      = (if e ∈ K then 1 else 0) + hd e - ((2 * H + T : ℕ) : ℤ)
        + (if e ∈ G.tree then ((2 * H + T : ℕ) : ℤ) else 0) := by
    intro e he
    have heN : e.val < N := by
      rw [hF] at he
      exact (Finset.mem_filter.mp he).2
    have hcard : (D.filter fun i => i.1 = e).card = if e ∈ K then 1 else 0 := hcardD e heN
    have hsplit := card_filter_edge D e
    rw [hcard] at hsplit
    have hl : ∑ a : Fin H, slotExp D ((e, Sum.inl a) : Slot m H T) = -2 * (H : ℤ) := by
      have h : ∀ a : Fin H, slotExp D ((e, Sum.inl a) : Slot m H T) = -2 := fun a => by
        simp [slotExp]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hr : ∑ b : Fin T, slotExp D ((e, Sum.inr b) : Slot m H T)
        = -(T : ℤ) - ∑ b : Fin T, if ((e, Sum.inr b) : Slot m H T) ∈ D then (1 : ℤ) else 0 := by
      have h : ∀ b : Fin T, slotExp D ((e, Sum.inr b) : Slot m H T)
          = -1 - (if ((e, Sum.inr b) : Slot m H T) ∈ D then (1 : ℤ) else 0) := fun b => by
        by_cases hb : ((e, Sum.inr b) : Slot m H T) ∈ D <;> simp [slotExp, hb]
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Graph.edgeExp, Fintype.sum_sum_type, hl, hr]
    have hhde : hd e = ∑ a : Fin H, if ((e, Sum.inl a) : Slot m H T) ∈ D then (1 : ℤ) else 0 := by
      rw [hhd]
    by_cases heK : e ∈ K <;> simp only [heK, ↓reduceIte] at hsplit ⊢ <;>
      push_cast at hsplit ⊢ <;> linarith
  have hinter : F ∩ G.tree = G.tree.filter fun j => j.val < N := by
    ext e
    rw [hF]
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hsum : ∑ e ∈ F, G.edgeExp K D e
      = ((F ∩ K).card : ℤ) + ∑ e ∈ F, hd e - ((2 * H + T : ℕ) : ℤ) * N + ((2 * H + T : ℕ) : ℤ) * R := by
    rw [Finset.sum_congr rfl hedge, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const, hFcard,
      Finset.sum_ite_mem,
      Finset.sum_const, hinter, ← hR]
    simp only [nsmul_eq_mul, mul_one]
    ring
  have hhdsum : (H : ℤ) * ((N : ℤ) - R) ≤ ∑ e ∈ F, hd e := by
    have hcomm : ∑ e ∈ F, hd e
        = ∑ a : Fin H, ∑ e ∈ F, if ((e, Sum.inl a) : Slot m H T) ∈ D then (1 : ℤ) else 0 := by
      rw [hhd]
      exact Finset.sum_comm
    have hconst : (H : ℤ) * ((N : ℤ) - R) = ∑ _a : Fin H, ((N : ℤ) - R) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcomm, hconst]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := G.card_hol_notMem_le _ D hD a N
    rw [← hR] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := F)
      (fun e : Fin m => ((e, Sum.inl a) : Slot m H T) ∈ D)
    have h3 : (F.filter fun e : Fin m => ((e, Sum.inl a) : Slot m H T) ∉ D)
        = Finset.univ.filter fun e : Fin m =>
          e.val < N ∧ ((e, Sum.inl a) : Slot m H T) ∉ D := by
      rw [hF, Finset.filter_filter]
    rw [h3, hFcard] at h2
    have h4 : ((F.filter fun e : Fin m => ((e, Sum.inl a) : Slot m H T) ∈ D).card : ℤ)
        = ∑ e ∈ F, if ((e, Sum.inl a) : Slot m H T) ∈ D then (1 : ℤ) else 0 :=
      Finset.natCast_card_filter _ _
    rw [← h4]
    have h5 : ((F.filter fun e : Fin m => ((e, Sum.inl a) : Slot m H T) ∈ D).card : ℤ)
        + ((Finset.univ.filter fun e : Fin m =>
          e.val < N ∧ ((e, Sum.inl a) : Slot m H T) ∉ D).card : ℤ) = N := by
      exact_mod_cast h2
    have h6 : ((Finset.univ.filter fun e : Fin m =>
        e.val < N ∧ ((e, Sum.inl a) : Slot m H T) ∉ D).card : ℤ) ≤ R := by
      exact_mod_cast h1
    linarith
  rw [← hF, hsum, ← hR]
  push_cast
  linarith

/-- **The exponents of the first edges add up to at least one.** Let the constant of `D`, for
the coefficient of `dt_K`, not vanish, let the first `N` edges belong to `K`, and let them
satisfy the rank inequality `(d - 1) N + 1 ≤ d r_N` with `d = H + T` and `r_N` the number of
edges of the greedy spanning tree among them. Then the sum of the exponents of the first `N`
edges is at least one. -/
theorem Graph.one_le_sum_edgeExp_of_card (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (K : Finset (Fin m))
    (D : Finset (Slot m H T)) (hD : G.slotConst l D ≠ 0) (N : ℕ) (hNm : N ≤ m)
    (hK : ∀ e : Fin m, e.val < N → e ∈ K)
    (hcardD : ∀ e : Fin m, e.val < N → (D.filter fun i => i.1 = e).card = 1)
    (hrank : (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N) :
    1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.val < N), G.edgeExp K D e := by
  have h := G.sum_edgeExp_lower l K D hD N hNm (fun e he => by
    rw [hcardD e he, ite_eq_left (hK e he)])
  have hsub : (Finset.univ.filter fun e : Fin m => e.val < N) ⊆ K :=
    fun e he => hK e (Finset.mem_filter.mp he).2
  rw [Finset.inter_eq_left.mpr hsub, Fin.card_filter_val_lt, min_eq_right hNm] at h
  have hrank' : ((H : ℤ) + T) * N + 1 ≤
      ((H : ℤ) + T) * (G.tree.filter fun j => j.val < N).card + N := by
    exact_mod_cast hrank
  linarith

/-- The exponents of the first edges add up to at least one, for the coefficient of `dt_K`. -/
theorem Graph.one_le_sum_edgeExp (G : Graph (n + 1) m) (K : Finset (Fin m))
    (D : Finset (Slot m H T))
    (hD : G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D ≠ 0) (N : ℕ) (hNm : N ≤ m)
    (hK : ∀ e : Fin m, e.val < N → e ∈ K)
    (hrank : (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N) :
    1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin m => e.val < N), G.edgeExp K D e := by
  refine G.one_le_sum_edgeExp_of_card _ K D hD N hNm hK (fun e he => ?_) hrank
  by_contra hne
  refine hD (G.slotConst_eq_zero_of_card K D e ?_)
  simp only [hK e he, ↓reduceIte]
  exact hne

/-- **The bound on the standard sector.** Let `Γ` be connected with `m + 1` edges, and let its
heads satisfy the rank inequality: for `1 ≤ N ≤ m`, `(d - 1) N + 1 ≤ d r_N`, with `d = H + T`
and `r_N` the number of edges of the greedy spanning tree among the first `N` edges. Then there
is a constant `C`, which depends on the graph, the momenta and the shifts, such that for
positive Schwinger times which increase with the edges, the last one being `1`, the coefficient
of the differentials of all the other times, multiplied by these times, is at most
`C √t_0`. -/
theorem Graph.sector_bound (G : Graph (n + 1) (m + 1)) (hG : G.Connected)
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) → Monotone t →
      t (Fin.last m) = 1 →
      ‖Grassmann.coeff (Finset.univ.erase (Fin.last m)) (G.omegaD T lam z q t)‖
          * ∏ e ∈ Finset.univ.erase (Fin.last m), t e
        ≤ C * Real.sqrt (t 0) := by
  classical
  obtain ⟨A, hA0, hAz, hA⟩ := G.exists_norm_coeff_omegaD_le (T := T) hG
    (Finset.univ.erase (Fin.last m)) lam z q
  refine ⟨∑ D, A D, Finset.sum_nonneg fun D _ => hA0 D, fun t ht hmono hlast => ?_⟩
  have hK0 : 0 ≤ ∏ e ∈ Finset.univ.erase (Fin.last m), t e :=
    Finset.prod_nonneg fun e _ => (ht e).le
  refine (mul_le_mul_of_nonneg_right (hA t ht) hK0).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hD : G.slotConst
      (Grassmann.coeff (Finset.univ.erase (Fin.last m)) ∘ₗ fibreMap n (m + 1) H T) D = 0
  · rw [hAz D hD, zero_mul, zero_mul, zero_mul]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hA0 D)
    refine (G.monomial_le _ D ht).trans ?_
    refine prod_zpow_le_of_partial_sums (fun e => Real.sqrt (t e))
      (fun e => Real.sqrt_pos.mpr (ht e)) (fun e e' h => Real.sqrt_le_sqrt (hmono h))
      (by simp [hlast]) _ ?_
    intro N hN1 hNm
    refine G.one_le_sum_edgeExp _ D hD N (hNm.trans (Nat.le_succ m)) ?_ (hrank N hN1 hNm)
    intro e he
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ e⟩
    intro h
    rw [h, Fin.val_last] at he
    omega

end HTProof

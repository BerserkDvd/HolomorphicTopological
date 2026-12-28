module

public import HTProof.Universal.GraphTestTerms
public import HTProof.Universal.GraphCount
public import HTProof.Universal.GraphSplitBerezin

/-!
# The integral of test data on the sector of increasing Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

* `Graph.slotConst_testFunctional_eq_zero_of_card`: for the functional of a coefficient of the
  test form, as for plane-wave data, the constant of a set of slots vanishes unless each edge
  of `K` has exactly one slot which carries a `dt` and the other edges none.
* `Graph.castAdd_mem_tree_append`: the greedy tree of a graph with auxiliary edges added
  after its own edges contains the greedy forest of the graph.
* `Graph.sector_bound_wA`: let the edges of the graph, in their order, satisfy the rank
  inequality `(d - 1) N + 1 ≤ d r_N` for every `N` from one to the number of edges. Then for
  test data with an envelope along auxiliary edges, and Schwinger times which increase with the
  edges and are at most one, the coefficient of all the `dt`, multiplied by all the times, is
  at most a constant times `√t_0`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- A scaling which fixes the differentials of the positions fixes the forms on the
positions. -/
theorem scale_posEmbed (κ : GraphDir n m H T → ℂ) (hκ : ∀ p : PosDir n H T, κ (Sum.inlₗ p) = 1)
    (x : Grassmann (PosDir n H T)) :
    Grassmann.scale κ (posEmbed (m := m) x) = posEmbed x := by
  have h : (Grassmann.scale κ).comp (posEmbed (n := n) (m := m) (H := H) (T := T))
      = posEmbed := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, posEmbed,
      ExteriorAlgebra.map_apply_ι, Grassmann.scale_ι]
    congr 1
    funext j
    revert j
    refine Lex.rec ?_
    rintro (p | e)
    · have h1 : κ (toLex (Sum.inl p)) = 1 := hκ p
      simp [h1]
    · simp
  exact DFunLike.congr_fun h x

/-- The functional of a coefficient of the test form is homogeneous under the scalings which
fix the differentials of the positions. -/
theorem testFunctional_scale (K : Finset (Fin m)) (I : Finset (PosDir n H T))
    (κ : GraphDir n m H T → ℂ) (hκ : ∀ p : PosDir n H T, κ (Sum.inlₗ p) = 1)
    (η : Grassmann (GraphDir n m H T)) :
    testFunctional K I (Grassmann.scale κ η)
      = (∏ j ∈ GraphDir.fibreSet K, κ j) * testFunctional K I η := by
  have h := coeff_fibreMap_scale K κ (posEmbed (Grassmann.monomial I) * η)
  rw [map_mul, scale_posEmbed κ hκ] at h
  exact h

/-- **A functional which the scaling of one `dt` multiplies by a constant.** If the scaling of
`dt_e` by two multiplies the functional by `c`, the constant of a set of slots vanishes unless
two to the number of its slots on the edge `e` is `c`. -/
theorem Graph.slotConst_eq_zero_of_scale (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (D : Finset (Slot m H T)) (e : Fin m) (c : ℂ)
    (hl : ∀ η, l (Grassmann.scale
      (fun j : GraphDir n m H T => if j = GraphDir.time e then 2 else 1) η) = c * l η)
    (h : (2 : ℂ) ^ (D.filter fun i => i.1 = e).card ≠ c) : G.slotConst l D = 0 := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : GraphDir n m H T → ℂ,
      κ = fun j => if j = GraphDir.time e then 2 else 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Slot m H T → (GraphDir n m H T → ℂ), u = fun i =>
      if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Grassmann (GraphDir n m H T),
      η = ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (u i)).prod := ⟨_, rfl⟩
  have hconst : G.slotConst l D = l η := by
    rw [Graph.slotConst, hη, hu]
  have htime : ∀ e' : Fin m, (GraphDir.time e' : GraphDir n m H T) = GraphDir.time e ↔ e' = e :=
    fun e' => GraphDir.time_inj
  have hκu : ∀ i : Slot m H T, κ * u i = (if i ∈ D ∧ i.1 = e then (2 : ℂ) else 1) • u i := by
    intro i
    funext j
    rw [hκ, hu]
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ D
    · simp only [hi, ↓reduceIte, true_and, timeVec, Pi.single_apply]
      by_cases hj : j = GraphDir.time i.1
      · subst hj
        simp only [htime, ↓reduceIte]
      · simp [hj]
    · simp only [hi, ↓reduceIte, false_and, one_mul]
      by_cases hj : j = GraphDir.time e
      · rw [hj, G.posE_time]
        simp
      · simp [hj]
  have hscale : Grassmann.scale κ η
      = (2 : ℂ) ^ (D.filter fun i => i.1 = e).card • η := by
    have h1 : η = (((slotList m H T).map u).map (ExteriorAlgebra.ι ℂ)).prod := by
      rw [hη, List.map_map]
      rfl
    have h3 : Grassmann.scale κ η = ((slotList m H T).map fun i =>
        (if i ∈ D ∧ i.1 = e then (2 : ℂ) else 1) • ExteriorAlgebra.ι ℂ (u i)).prod := by
      rw [h1, Grassmann.scale_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, hκu, map_smul]
    have hfilt : (Finset.univ.filter fun i : Slot m H T => i ∈ D ∧ i.1 = e)
        = D.filter fun i => i.1 = e := by
      ext i
      simp
    rw [h3, prod_map_smul, ← hη, ← List.prod_toFinset _ slotList_nodup, slotList_toFinset,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilt]
  have h1 := hl η
  rw [← hκ, hscale, map_smul, smul_eq_mul] at h1
  rw [hconst]
  by_contra hne
  exact h (mul_right_cancel₀ hne h1)

/-- **Each edge of `K` gives exactly one `dt`, for test data.** -/
theorem Graph.slotConst_testFunctional_eq_zero_of_card (G : Graph (n + 1) m)
    (K : Finset (Fin m)) (I : Finset (PosDir n H T)) (D : Finset (Slot m H T)) (e : Fin m)
    (h : (D.filter fun i => i.1 = e).card ≠ if e ∈ K then 1 else 0) :
    G.slotConst (testFunctional K I) D = 0 := by
  classical
  refine G.slotConst_eq_zero_of_scale _ D e (if e ∈ K then 2 else 1) (fun η => ?_) ?_
  · rw [testFunctional_scale K I _ (fun p => by simp [GraphDir.time, Sum.inlₗ, Sum.inrₗ]) η]
    congr 1
    have hdisj : Disjoint (GraphDir.posList : List (GraphDir n m H T)).toFinset
        (K.image GraphDir.time) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hj'
      exact time_notMem_posList e' (List.mem_toFinset.mp hj)
    rw [GraphDir.fibreSet, Finset.prod_union hdisj,
      Finset.prod_image fun x _ y _ h => GraphDir.time_inj.mp h]
    have hpos : ∏ j ∈ (GraphDir.posList : List (GraphDir n m H T)).toFinset,
        (if j = GraphDir.time e then (2 : ℂ) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ GraphDir.time e := fun h => time_notMem_posList e (h ▸ List.mem_toFinset.mp hj)
      simp [hne]
    rw [hpos, one_mul]
    simp only [GraphDir.time_inj]
    rw [Finset.prod_ite_eq']
  · by_cases heK : e ∈ K
    · simp only [heK, ↓reduceIte] at h ⊢
      intro h2
      apply h
      have h3 : (2 : ℕ) ^ (D.filter fun i => i.1 = e).card = 2 ^ 1 := by
        have h4 : (2 : ℂ) ^ (D.filter fun i => i.1 = e).card = (2 : ℂ) ^ 1 := by
          rw [h2, pow_one]
        exact_mod_cast h4
      exact Nat.pow_right_injective (le_refl 2) h3
    · simp only [heK, ↓reduceIte] at h ⊢
      intro h2
      apply h
      have h3 : (2 : ℕ) ^ (D.filter fun i => i.1 = e).card = 2 ^ 0 := by
        have h4 : (2 : ℂ) ^ (D.filter fun i => i.1 = e).card = (2 : ℂ) ^ 0 := by
          rw [h2, pow_zero]
        exact_mod_cast h4
      exact Nat.pow_right_injective (le_refl 2) h3

theorem Graph.incVec_append_left (G : Graph (n + 1) m) (A : Graph (n + 1) mA) (i : Fin m) :
    (G.append A).incVec (Fin.castAdd mA i) = G.incVec i := by
  funext v
  simp only [Graph.incVec, Graph.incidence, Graph.append_src_left, Graph.append_tgt_left]

/-- **The greedy tree of a graph with auxiliary edges added after its own** contains the
greedy forest of the graph. -/
theorem Graph.castAdd_mem_tree_append (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (i : Fin m) : Fin.castAdd mA i ∈ (G.append A).tree ↔ i ∈ G.tree := by
  have himg : (G.append A).incVec '' {k | k < Fin.castAdd mA i} = G.incVec '' {k | k < i} := by
    ext w
    constructor
    · rintro ⟨k', hk', rfl⟩
      have hlt : k'.val < i.val := hk'
      have hkm : k'.val < m := hlt.trans i.isLt
      refine ⟨⟨k'.val, hkm⟩, hlt, ?_⟩
      rw [← G.incVec_append_left A ⟨k'.val, hkm⟩]
      congr 1
    · rintro ⟨k', hk', rfl⟩
      exact ⟨Fin.castAdd mA k', hk', G.incVec_append_left A k'⟩
  rw [Graph.tree, Graph.tree, mem_greedy, mem_greedy, G.incVec_append_left, himg]

/-- A product over the greedy tree of the graph with auxiliary edges: the edges of the graph,
and the auxiliary edges. -/
theorem Graph.prod_tree_append (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (F : Fin (m + mA) → ℝ) :
    ∏ k' ∈ (G.append A).tree, F k'
      = (∏ i ∈ G.tree, F (Fin.castAdd mA i))
        * ∏ j ∈ Finset.univ.filter (fun j : Fin mA => Fin.natAdd m j ∈ (G.append A).tree),
          F (Fin.natAdd m j) := by
  classical
  have h : ∏ k' ∈ (G.append A).tree, F k'
      = ∏ k' : Fin (m + mA), if k' ∈ (G.append A).tree then F k' else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h, Fin.prod_univ_add, Finset.prod_filter]
  congr 1
  simp only [G.castAdd_mem_tree_append A]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **The bound on the sector of increasing Schwinger times, for test data.** -/
theorem Graph.sector_bound_wA (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m + 1 →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) → Monotone t →
      t (Fin.last m) ≤ 1 →
      ‖Grassmann.coeff Finset.univ (G.wA a q t)‖ * ∏ e, t e ≤ C * Real.sqrt (t 0) := by
  classical
  obtain ⟨Q, hQ0, hQz, hQ⟩ := G.exists_norm_coeff_wA_le A hGA hτ ha Finset.univ q
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = ∏ j ∈ Finset.univ.filter
      (fun j : Fin mA => Fin.natAdd (m + 1) j ∈ (G.append A).tree),
      Real.sqrt (τ j) ^ (2 * H + T) := ⟨_, rfl⟩
  have hcA0 : 0 ≤ cA := by
    rw [hcA]
    exact Finset.prod_nonneg fun j _ => pow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨cA * ∑ I, ∑ D, Q I D, mul_nonneg hcA0
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun D _ => hQ0 I D),
    fun t ht hmono hlast => ?_⟩
  have hK0 : 0 ≤ ∏ e, t e := Finset.prod_nonneg fun e _ => (ht e).le
  have htree : ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)
      = (∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * cA := by
    rw [G.prod_tree_append A, hcA]
    simp only [Fin.append_left, Fin.append_right]
  refine (mul_le_mul_of_nonneg_right (hQ t ht) hK0).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hD : G.slotConst (testFunctional Finset.univ I) D = 0
  · rw [hQz I D hD, zero_mul, zero_mul, mul_zero, zero_mul]
  · rw [htree]
    have hmon : ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * ∏ e, t e
        ≤ Real.sqrt (t 0) := by
      have h1 := G.monomial_le (Finset.univ : Finset (Fin (m + 1))) D ht
      refine h1.trans ?_
      refine prod_zpow_le_of_partial_sums_le (fun e => Real.sqrt (t e))
        (fun e => Real.sqrt_pos.mpr (ht e)) (fun e e' h => Real.sqrt_le_sqrt (hmono h))
        (by
          have h := Real.sqrt_le_sqrt hlast
          rwa [Real.sqrt_one] at h) _ ?_
      intro N hN1 hNm
      refine G.one_le_sum_edgeExp_of_card (testFunctional Finset.univ I) Finset.univ D hD N hNm
        (fun e _ => Finset.mem_univ e) (fun e _ => ?_) (hrank N hN1 hNm)
      by_contra hne
      refine hD (G.slotConst_testFunctional_eq_zero_of_card Finset.univ I D e ?_)
      simp only [Finset.mem_univ, ↓reduceIte]
      exact hne
    calc Q I D * ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ((∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * cA)) * ∏ e, t e
        = cA * Q I D * (((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * ∏ e, t e) := by ring
      _ ≤ cA * Q I D * Real.sqrt (t 0) :=
          mul_le_mul_of_nonneg_left hmon (mul_nonneg hcA0 (hQ0 I D))
      _ = cA * Q I D * Real.sqrt (t 0) := rfl

end HTProof

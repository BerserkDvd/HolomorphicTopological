module

public import HTProof.Universal.GraphTestScale
public import HTProof.Universal.GraphTestCount
public import HTProof.Universal.GraphFace

/-!
# The bound on the faces where one Schwinger time is the largest, for test data

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(d). No field appears here.

The graph has its last vertex at the origin and the test form has a Gaussian envelope along
auxiliary edges which, with the graph, are connected.

* `Graph.coeff_wA_permEdges`: each coefficient of the integral of test data, for the graph
  with its edges reordered.
* `Graph.sector_bound_wA_scale`, `Graph.face_bound_wA_scale`: uniform in the largest time
  up to one. The exponent of its square root is determined by the full rank.
* `Graph.sector_bound_wA_of`: on the sector of increasing times with the last time `1`, the
  coefficient of a set `K` of `dt` which contains all but possibly the last, times the times of
  `K`, is at most `C √t_0`. Only the rank inequality for proper prefixes is used.
* `Graph.face_bound_wA`: if `τ(Γ[S]) ≥ 0` for every set `S` of at least two vertices, the
  coefficient of all the `dt` but `dt_(e₀)`, times the other times, is at most `C √t_e` for
  every edge `e`, where `t_(e₀) = 1` is the largest time.
* `Graph.face_bound_wA_le`: the same where the largest time is `Λ > 0`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- **A coefficient of the integral of test data, for the graph with its edges reordered.** -/
theorem Graph.coeff_wA_permEdges (G : Graph (n + 1) m) (σ : Equiv.Perm (Fin m))
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (K : Finset (Fin m)) :
    Grassmann.coeff K ((G.permEdges σ).wA a q t)
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        * Grassmann.coeff K (Grassmann.relabel (⇑σ)
          (G.wA a (Prod.map σ id ∘ q) fun e => t (σ.symm e))) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ b : Grassmann (Fin m),
      Grassmann.coeff K (Grassmann.relabel (⇑σ) b)
        = c * Grassmann.coeff (K.map σ.toEmbedding) b :=
    ⟨_, fun b => Grassmann.coeff_relabel_perm σ K b⟩
  rw [hc, Graph.coeff_wA_eq_integral, Graph.coeff_wA_eq_integral, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hform := G.anchoredForm_permEdges σ (0 : Fin n → Fin H → ℂ) (0 : Fin m → Fin H → ℂ) ht x
  have hz : (0 : Fin m → Fin H → ℂ) ∘ σ = 0 := rfl
  rw [hz] at hform
  simp only
  rw [G.zFactor_permEdges, hform, mul_smul_comm, ← relabel_permDir_posEmbed σ (a x), ← map_mul,
    map_smul, fibreMap_relabel_permDir, map_smul, hc, permTimes_apply,
    relabel_permDir_posEmbed]
  simp only [smul_eq_mul]
  ring

/-- Keep a lower bound `b` on the full exponent sum. The proper prefixes provide
the square root of the ratio of the first time to the last. -/
theorem Graph.sector_bound_wA_scale (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (K : Finset (Fin (m + 1))) (hKm : ∀ e : Fin (m + 1), e.val < m → e ∈ K)
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N)
    (b : ℤ) (hb : b ≤ K.card + ((H : ℤ) + T) * ((G.tree.card : ℤ) - (m + 1 : ℕ)))
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) → Monotone t →
      t (Fin.last m) ≤ 1 →
      ‖Grassmann.coeff K (G.wA a q t)‖ * ∏ e ∈ K, t e ≤ C * (Real.sqrt (t 0) * Real.sqrt (t (Fin.last m)) ^ (b - 1)) := by
  classical
  obtain ⟨Q, hQ0, hQz, hQ⟩ := G.exists_norm_coeff_wA_le A hGA hτ ha K q
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = ∏ j ∈ Finset.univ.filter
      (fun j : Fin mA => Fin.natAdd (m + 1) j ∈ (G.append A).tree),
      Real.sqrt (τ j) ^ (2 * H + T) := ⟨_, rfl⟩
  have hcA0 : 0 ≤ cA := by
    rw [hcA]
    exact Finset.prod_nonneg fun j _ => pow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨cA * ∑ I, ∑ D, Q I D, mul_nonneg hcA0
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun D _ => hQ0 I D),
    fun t ht hmono hlast => ?_⟩
  have hK0 : 0 ≤ ∏ e ∈ K, t e := Finset.prod_nonneg fun e _ => (ht e).le
  have htree : ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)
      = (∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * cA := by
    rw [G.prod_tree_append A, hcA]
    simp only [Fin.append_left, Fin.append_right]
  refine (mul_le_mul_of_nonneg_right (hQ t ht) hK0).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hD : G.slotConst (testFunctional K I) D = 0
  · rw [hQz I D hD, zero_mul, zero_mul, mul_zero, zero_mul]
  · rw [htree]
    have hmon : ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * ∏ e ∈ K, t e
        ≤ Real.sqrt (t 0) * Real.sqrt (t (Fin.last m)) ^ (b - 1) := by
      have hcard (e : Fin (m + 1)) :
          (D.filter fun i => i.1 = e).card = if e ∈ K then 1 else 0 :=
        Classical.byContradiction fun h => hD (G.slotConst_testFunctional_eq_zero_of_card K I D e h)
      have htotal := G.sum_edgeExp_lower _ K D hD (m + 1) le_rfl (fun e _ => hcard e)
      have hall (s : Finset (Fin (m + 1))) : s.filter (fun e => e.val < m + 1) = s :=
        Finset.filter_true_of_mem fun e _ => e.isLt
      rw [hall, hall, Finset.univ_inter] at htotal
      refine (G.monomial_le K D ht).trans ?_
      refine (prod_zpow_le_with_last (fun e => Real.sqrt (t e))
        (fun e => Real.sqrt_pos.mpr (ht e)) (fun e e' h => Real.sqrt_le_sqrt (hmono h))
        (G.edgeExp K D) ?_).trans ?_
      · intro N hN1 hNm
        have hKN : ∀ e : Fin (m + 1), e.val < N → e ∈ K := fun e he => hKm e (by omega)
        exact G.one_le_sum_edgeExp_of_card _ K D hD N (hNm.trans (Nat.le_succ m)) hKN
          (fun e he => by rw [hcard e, ite_eq_left (hKN e he)]) (hrank N hN1 hNm)
      · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀
          (Real.sqrt_pos.mpr (ht _)) (by simpa using Real.sqrt_le_sqrt hlast)
          (sub_le_sub_right (hb.trans htotal) 1)) (Real.sqrt_nonneg _)
    calc Q I D * ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ((∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * cA)) * ∏ e ∈ K, t e
        = cA * Q I D * (((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * ∏ e ∈ K, t e) := by ring
      _ ≤ cA * Q I D * (Real.sqrt (t 0) * Real.sqrt (t (Fin.last m)) ^ (b - 1)) :=
          mul_le_mul_of_nonneg_left hmon (mul_nonneg hcA0 (hQ0 I D))
      _ = cA * Q I D * (Real.sqrt (t 0) * Real.sqrt (t (Fin.last m)) ^ (b - 1)) := rfl

/-- **The bound on the sector of increasing Schwinger times with the last time one, for test
data.** The set `K` contains every edge but possibly the last. -/
theorem Graph.sector_bound_wA_of (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (K : Finset (Fin (m + 1))) (hKm : ∀ e : Fin (m + 1), e.val < m → e ∈ K)
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun j => j.val < N).card + N)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) → Monotone t →
      t (Fin.last m) = 1 →
      ‖Grassmann.coeff K (G.wA a q t)‖ * ∏ e ∈ K, t e ≤ C * Real.sqrt (t 0) := by
  obtain ⟨C, hC0, hC⟩ := G.sector_bound_wA_scale A hGA hτ ha K hKm hrank _ le_rfl q
  refine ⟨C, hC0, fun t ht hmono hlast => ?_⟩
  simpa only [hlast, Real.sqrt_one, one_zpow, mul_one] using hC t ht hmono hlast.le

section Faces

variable (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
  {τ : Fin mA → ℝ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- **Uniform face bound for all largest times up to one.** The hypothesis on `b`
only involves the rank of the full edge set. For a connected graph lifted by an
isolated vertex one can take `b = τ(Γ)`. -/
theorem Graph.face_bound_wA_scale (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (b : ℤ) (hb : ∀ σ : Equiv.Perm (Fin (m + 1)),
      b ≤ (m : ℤ) + ((H : ℤ) + T) * (((G.permEdges σ).tree.card : ℤ) - (m + 1 : ℕ)))
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e₀ : Fin (m + 1)) (t : Fin (m + 1) → ℝ), (∀ e, 0 < t e) →
      (∀ e, t e ≤ t e₀) → t e₀ ≤ 1 → ∀ e₁ : Fin (m + 1),
      ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
          * ∏ e ∈ Finset.univ.erase e₀, t e
        ≤ C * (Real.sqrt (t e₁) * Real.sqrt (t e₀) ^ (b - 1)) := by
  classical
  have hKlast : ∀ e : Fin (m + 1), e.val < m → e ∈ Finset.univ.erase (Fin.last m) :=
    fun e he => Finset.mem_erase.mpr ⟨fun h => by
      rw [h, Fin.val_last] at he
      omega, Finset.mem_univ e⟩
  choose Cs hCs0 hCs using fun σ : Equiv.Perm (Fin (m + 1)) =>
    (G.permEdges σ).sector_bound_wA_scale A (hGA.permEdges_append σ) hτ ha
      (Finset.univ.erase (Fin.last m)) hKlast
      (fun N hN1 hNm =>
        G.rank_permEdges_of_tau_nonneg hL σ N hN1 (hNm.trans (Nat.le_succ m)))
      b (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
        exact hb σ) (Prod.map σ.symm id ∘ q)
  choose c hc using fun σ : Equiv.Perm (Fin (m + 1)) =>
    Grassmann.exists_coeff_map_perm σ (Finset.univ.erase (Fin.last m))
  refine ⟨∑ σ, ‖c σ‖ * Cs σ,
    Finset.sum_nonneg fun σ _ => mul_nonneg (norm_nonneg _) (hCs0 σ), ?_⟩
  intro e₀ t ht hmax hone e₁
  obtain ⟨σ, hmono, hlast⟩ := exists_sort_last t e₀ hmax
  have hKmap : (Finset.univ.erase (Fin.last m)).map σ.toEmbedding = Finset.univ.erase e₀ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact fun h => hi (σ.injective (h.trans hlast.symm))
    · intro hj
      refine ⟨σ.symm j, fun h => hj ?_, σ.apply_symm_apply j⟩
      rw [← hlast, ← h, σ.apply_symm_apply]
  have hperm := G.coeff_wA_permEdges σ a (Prod.map σ.symm id ∘ q) (t := t ∘ σ)
    (fun e => ht _) (Finset.univ.erase (Fin.last m))
  have hfun : (fun e => (t ∘ σ) (σ.symm e)) = t := funext fun e => by simp
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun i => Prod.ext (σ.apply_symm_apply _) rfl
  rw [hfun, hq] at hperm
  have hs : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)‖ = 1 := by
    rw [norm_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hnorm2 : ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
      = ‖c σ‖ * ‖Grassmann.coeff (Finset.univ.erase (Fin.last m))
        ((G.permEdges σ).wA a (Prod.map σ.symm id ∘ q) (t ∘ σ))‖ := by
    rw [hperm, norm_mul, hs, one_mul, ← hKmap, hc σ, norm_mul]
  have hprod : ∏ e ∈ Finset.univ.erase e₀, t e
      = ∏ e ∈ Finset.univ.erase (Fin.last m), (t ∘ σ) e := by
    rw [← hKmap, Finset.prod_map]
    rfl
  have hsect := hCs σ (t ∘ σ) (fun e => ht _) hmono (by
    simpa only [Function.comp_apply, hlast] using hone)
  rw [show (t ∘ σ) (Fin.last m) = t e₀ by simp [hlast]] at hsect
  have hsqrt : Real.sqrt ((t ∘ σ) 0) ≤ Real.sqrt (t e₁) := by
    refine Real.sqrt_le_sqrt ?_
    have h := hmono (Fin.zero_le (σ.symm e₁))
    simpa using h
  have hterm : ‖c σ‖ * Cs σ ≤ ∑ σ', ‖c σ'‖ * Cs σ' :=
    Finset.single_le_sum (f := fun σ' => ‖c σ'‖ * Cs σ')
      (fun σ' _ => mul_nonneg (norm_nonneg _) (hCs0 σ')) (Finset.mem_univ σ)
  have hpow : 0 ≤ Real.sqrt (t e₀) ^ (b - 1) := (zpow_pos (Real.sqrt_pos.mpr (ht _)) _).le
  calc ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
        * ∏ e ∈ Finset.univ.erase e₀, t e
      = ‖c σ‖ * (‖Grassmann.coeff (Finset.univ.erase (Fin.last m))
          ((G.permEdges σ).wA a (Prod.map σ.symm id ∘ q) (t ∘ σ))‖
        * ∏ e ∈ Finset.univ.erase (Fin.last m), (t ∘ σ) e) := by
        rw [hnorm2, hprod, mul_assoc]
    _ ≤ ‖c σ‖ * (Cs σ * (Real.sqrt (t e₁) * Real.sqrt (t e₀) ^ (b - 1))) :=
        mul_le_mul_of_nonneg_left (hsect.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt hpow) (hCs0 σ))) (norm_nonneg _)
    _ = ‖c σ‖ * Cs σ * (Real.sqrt (t e₁) * Real.sqrt (t e₀) ^ (b - 1)) :=
        (mul_assoc _ _ _).symm
    _ ≤ (∑ σ', ‖c σ'‖ * Cs σ') * (Real.sqrt (t e₁) * Real.sqrt (t e₀) ^ (b - 1)) :=
        mul_le_mul_of_nonneg_right hterm (mul_nonneg (Real.sqrt_nonneg _) hpow)

/-- **The bound on every face where one time is one and the largest, for test data.** -/
theorem Graph.face_bound_wA (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e₀ : Fin (m + 1)) (t : Fin (m + 1) → ℝ), (∀ e, 0 < t e) →
      (∀ e, t e ≤ t e₀) → t e₀ = 1 → ∀ e₁ : Fin (m + 1),
      ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
          * ∏ e ∈ Finset.univ.erase e₀, t e
        ≤ C * Real.sqrt (t e₁) := by
  obtain ⟨C, hC0, hC⟩ := G.face_bound_wA_scale A hGA hτ ha hL
    (-((H : ℤ) + T) * (m + 1 : ℕ)) (fun σ => by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (H : ℤ) + T by omega)
        (Int.natCast_nonneg (G.permEdges σ).tree.card)]) q
  refine ⟨C, hC0, fun e₀ t ht hmax hone e₁ => ?_⟩
  simpa only [hone, Real.sqrt_one, one_zpow, mul_one] using hC e₀ t ht hmax hone.le e₁

/-- **The bound on every face where one time is `Λ` and the largest, for test data.** -/
theorem Graph.face_bound_wA_le (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e₀ : Fin (m + 1)) (t : Fin (m + 1) → ℝ), (∀ e, 0 < t e) →
      (∀ e, t e ≤ t e₀) → t e₀ = Λ → ∀ e₁ : Fin (m + 1),
      ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
          * ∏ e ∈ Finset.univ.erase e₀, t e
        ≤ C * Real.sqrt (t e₁) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt Λ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr hΛ
  have hr2 : r ^ 2 = Λ := by
    rw [hr]
    exact Real.sq_sqrt hΛ.le
  have hr2pos : 0 < r ^ 2 := pow_pos hr0 2
  obtain ⟨C, hC0, hC⟩ := G.face_bound_wA A hGA (τ := fun b => (r ^ 2)⁻¹ * τ b)
    (fun b => mul_pos (inv_pos.mpr hr2pos) (hτ b)) (enveloped_rescaleForm A ha r) hL q
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = ‖(r : ℂ) ^ (H * n) * ((r : ℂ)⁻¹) ^ (k + H * (m + 1) + 2 * m)‖ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact norm_nonneg _
  refine ⟨κ * (r ^ 2) ^ m * C * r⁻¹,
    mul_nonneg (mul_nonneg (mul_nonneg hκ0 (pow_nonneg hr2pos.le _)) hC0)
      (inv_nonneg.mpr hr0.le), fun e₀ t ht hmax htop e₁ => ?_⟩
  obtain ⟨t', ht'⟩ : ∃ t' : Fin (m + 1) → ℝ, t' = (r ^ 2)⁻¹ • t := ⟨_, rfl⟩
  have htt : t = r ^ 2 • t' := by
    rw [ht', smul_smul, mul_inv_cancel₀ hr2pos.ne', one_smul]
  have ht'pos : ∀ e, 0 < t' e := fun e => by
    rw [ht']
    exact mul_pos (inv_pos.mpr hr2pos) (ht e)
  have ht'max : ∀ e, t' e ≤ t' e₀ := fun e => by
    rw [ht']
    exact mul_le_mul_of_nonneg_left (hmax e) (inv_pos.mpr hr2pos).le
  have ht'top : t' e₀ = 1 := by
    rw [ht', Pi.smul_apply, smul_eq_mul, htop, hr2, inv_mul_cancel₀ hΛ.ne']
  have hcard : (Finset.univ.erase e₀).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ, Fintype.card_fin]
    rfl
  have hprod : ∏ e ∈ Finset.univ.erase e₀, t e
      = (r ^ 2) ^ m * ∏ e ∈ Finset.univ.erase e₀, t' e := by
    rw [htt]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsqrt : Real.sqrt (t' e₁) = r⁻¹ * Real.sqrt (t e₁) := by
    rw [htt, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le,
      ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
  have hnorm : ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
      = κ * ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA (rescaleForm r a) q t')‖ := by
    rw [htt, G.coeff_wA_scale a q ht'pos hr0, norm_mul, hκ, hcard]
  calc ‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA a q t)‖
        * ∏ e ∈ Finset.univ.erase e₀, t e
      = κ * (r ^ 2) ^ m
        * (‖Grassmann.coeff (Finset.univ.erase e₀) (G.wA (rescaleForm r a) q t')‖
          * ∏ e ∈ Finset.univ.erase e₀, t' e) := by
        rw [hnorm, hprod]
        ring
    _ ≤ κ * (r ^ 2) ^ m * (C * Real.sqrt (t' e₁)) :=
        mul_le_mul_of_nonneg_left (hC e₀ t' ht'pos ht'max ht'top e₁)
          (mul_nonneg hκ0 (pow_nonneg hr2pos.le _))
    _ = κ * (r ^ 2) ^ m * C * r⁻¹ * Real.sqrt (t e₁) := by
        rw [hsqrt]
        ring

end Faces

end HTProof

module

public import HTProof.Analysis.BoxMajorant
public import HTProof.Universal.GraphBoxWord
public import HTProof.Universal.GraphTestFace

/-!
# Bounds on faces inside a Schwinger cube

Layer U, statement U8(d). The marked time need not be the largest.
Multiplication by its square root restores the missing unit in every
prefix of the ordered times. At a strict rank inequality this factor
can be moved past that prefix.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m M H T k : ℕ}

/-- The rank inequality has one extra unit at each prefix between the
marked edge and the edge whose time supplies the square root. -/
def Graph.RankGap (G : Graph (n + 1) M) (d : ℕ) (e j : Fin M) : Prop :=
  ∀ N : ℕ, e.val < N → N ≤ j.val →
    d * N + 2 ≤ d * (G.tree.filter fun i => i.val < N).card + N

namespace Graph

variable (G : Graph (n + 1) (m + 1)) {L : ℝ}

private theorem interior_prefix
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m + 1 →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun i => i.val < N).card + N)
    (e j : Fin (m + 1)) (hj : G.RankGap (H + T) e j)
    (I : Finset (PosDir n H T)) (D : Finset (Slot (m + 1) H T))
    (hD : G.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0)
    (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ m + 1) :
    1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < N),
      (G.edgeExp (Finset.univ.erase e) D i + if i = j then (1 : ℤ) else 0) := by
  have h := G.sum_edgeExp_lower _ (Finset.univ.erase e) D hD N hN fun i _ => by
    by_contra h
    exact hD (G.slotConst_testFunctional_eq_zero_of_card _ I D i h)
  rw [Finset.inter_erase, Finset.inter_univ] at h
  have hr : ((H : ℤ) + T) * N + 1 ≤
      ((H : ℤ) + T) * (G.tree.filter fun i => i.val < N).card + N := by
    exact_mod_cast hrank N h1 hN
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases he : e.val < N
  · rw [Finset.card_erase_of_mem (show e ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < N) by simp [he]),
      Fin.card_filter_val_lt, min_eq_right hN, Nat.cast_sub h1, Nat.cast_one] at h
    split
    · linarith
    · rename_i hn
      have hr' : ((H : ℤ) + T) * N + 2 ≤
          ((H : ℤ) + T) * (G.tree.filter fun i => i.val < N).card + N := by
        exact_mod_cast hj N he (le_of_not_gt hn)
      linarith
  · rw [Finset.erase_eq_of_notMem (show e ∉ Finset.univ.filter (fun i : Fin (m + 1) => i.val < N) by simp [he]),
      Fin.card_filter_val_lt, min_eq_right hN] at h
    split <;> linarith

/-- Strict rank at every prefix containing j. Such a prefix supplies an
integrable factor also in the unscaled variables of a maximal collision. -/
def RankTail (d : ℕ) (j : Fin (m + 1)) : Prop :=
  ∀ N : ℕ, j.val < N → N ≤ m + 1 →
    d * N + 2 ≤ d * (G.tree.filter fun i => i.val < N).card + N

private theorem exterior_prefix
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m + 1 →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun i => i.val < N).card + N)
    (e j : Fin (m + 1)) (hj : G.RankTail (H + T) j)
    (I : Finset (PosDir n H T)) (D : Finset (Slot (m + 1) H T))
    (hD : G.slotConst (testFunctional (Finset.univ.erase e) I) D ≠ 0)
    (N : ℕ) (h1 : 1 ≤ N) (hN : N ≤ m + 1) :
    1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < N),
      (G.edgeExp (Finset.univ.erase e) D i +
        ((if i = 0 then (1 : ℤ) else 0) - if i = j then (1 : ℤ) else 0)) := by
  have h := G.sum_edgeExp_lower _ (Finset.univ.erase e) D hD N hN fun i _ => by
    by_contra h
    exact hD (G.slotConst_testFunctional_eq_zero_of_card _ I D i h)
  have ha : N - 1 ≤ ((Finset.univ.filter (fun i : Fin (m + 1) => i.val < N)) ∩
      Finset.univ.erase e).card := by
    rw [Finset.inter_erase, Finset.inter_univ, Finset.card_erase_eq_ite,
      Fin.card_filter_val_lt, min_eq_right hN]
    split <;> omega
  have hc := Int.ofNat_le.mpr ha
  rw [Nat.cast_sub h1, Nat.cast_one] at hc
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, ite_eq_left (show 0 < N by omega)]
  split
  · rename_i hlt
    have hr : ((H : ℤ) + T) * N + 2 ≤
        ((H : ℤ) + T) * (G.tree.filter fun i => i.val < N).card + N := by
      exact_mod_cast hj N hlt hN
    linarith
  · have hr : ((H : ℤ) + T) * N + 1 ≤
        ((H : ℤ) + T) * (G.tree.filter fun i => i.val < N).card + N := by
      exact_mod_cast hrank N h1 hN
    linarith

/-- Both estimates follow from the same ordered monomial bound. In the
exterior case transfer the gain from the first time to time j. -/
noncomputable def timeWeight (exterior : Bool) (t : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :=
  if exterior then Real.sqrt (t 0) / Real.sqrt (t j) else Real.sqrt (t j)

def WeightRank (exterior : Bool) (d : ℕ) (e j : Fin (m + 1)) :=
  if exterior then G.RankTail d j else G.RankGap d e j

theorem weighted_sector_bound (exterior : Bool) (A : Graph (n + 1) M) (hGA : (G.append A).Connected)
    {τ : Fin M → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m + 1 →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun i => i.val < N).card + N)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (e j : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ (G.WeightRank exterior (H + T) e j →
      ∀ t : Fin (m + 1) → ℝ, (∀ i, 0 < t i) → Monotone t → t (Fin.last m) ≤ L →
        ‖Grassmann.coeff (Finset.univ.erase e) (G.wA a q t)‖ *
          (∏ i ∈ Finset.univ.erase e, t i) * timeWeight exterior t j ≤ C * Real.sqrt (t 0)) := by
  classical
  let K := Finset.univ.erase e
  obtain ⟨Q, hQ0, hQz, hQ⟩ := G.exists_norm_coeff_wA_le A hGA hτ ha K q
  let cA := ∏ b ∈ Finset.univ.filter (fun b : Fin M => Fin.natAdd (m + 1) b ∈ (G.append A).tree),
    Real.sqrt (τ b) ^ (2 * H + T)
  let β := fun (D : Finset (Slot (m + 1) H T)) i =>
    G.edgeExp K D i + if exterior then
      ((if i = 0 then (1 : ℤ) else 0) - if i = j then (1 : ℤ) else 0)
    else if i = j then (1 : ℤ) else 0
  have hw (t : Fin (m + 1) → ℝ) (ht : ∀ i, 0 < t i) : 0 ≤ timeWeight exterior t j := by
    unfold timeWeight
    split <;> positivity
  let B := fun D => Real.sqrt L ^ ((∑ i, β D i) - 1)
  have hcA : 0 ≤ cA := Finset.prod_nonneg fun b _ => pow_nonneg (Real.sqrt_nonneg _) _
  have hB (D) : 0 ≤ B D := (zpow_pos (Real.sqrt_pos.mpr hL) _).le
  refine ⟨∑ I, ∑ D, Q I D * cA * B D, Finset.sum_nonneg fun I _ =>
    Finset.sum_nonneg fun D _ => mul_nonneg (mul_nonneg (hQ0 I D) hcA) (hB D),
    fun hj t ht hmono htop => ?_⟩
  have htree : ∏ b ∈ (G.append A).tree, Real.sqrt (Fin.append t τ b) ^ (2 * H + T) =
      (∏ i ∈ G.tree, Real.sqrt (t i) ^ (2 * H + T)) * cA := by
    rw [G.prod_tree_append A]
    simp only [Fin.append_left, Fin.append_right, cA]
  have hK : 0 ≤ ∏ i ∈ K, t i := Finset.prod_nonneg fun i _ => (ht i).le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQ t ht) hK)
    (hw t ht)).trans ?_
  simp only [Finset.sum_mul, htree]
  refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun D _ => ?_
  by_cases hD : G.slotConst (testFunctional K I) D = 0
  · simp [hQz I D hD]
  have hp (N) (h1 : 1 ≤ N) (hN : N ≤ m + 1) :
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val < N), β D i := by
    cases exterior
    · exact G.interior_prefix hrank e j hj I D hD N h1 hN
    · exact G.exterior_prefix hrank e j hj I D hD N h1 hN
  have htotal : 1 ≤ ∑ i, β D i := by
    have hall : Finset.univ.filter (fun i : Fin (m + 1) => i.val < m + 1) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.isLt
    simpa only [hall] using hp (m + 1) (by omega) le_rfl
  have hprod : (∏ i, Real.sqrt (t i) ^ β D i) =
      (∏ i, Real.sqrt (t i) ^ G.edgeExp K D i) * timeWeight exterior t j := by
    cases exterior <;>
      simp only [β, timeWeight, Bool.false_eq_true, ↓reduceIte, zpow_add₀ (Real.sqrt_pos.mpr (ht _)).ne',
        zpow_sub₀ (Real.sqrt_pos.mpr (ht _)).ne', Finset.prod_mul_distrib,
        Finset.prod_div_distrib] <;> simp [Finset.prod_ite_eq']
  have hz := prod_zpow_le_with_last (fun i => Real.sqrt (t i)) (fun i => Real.sqrt_pos.mpr (ht i))
    (fun _ _ h => Real.sqrt_le_sqrt (hmono h)) (β D)
    (fun N h1 hN => hp N h1 (hN.trans (Nat.le_succ m)))
  rw [hprod] at hz
  have hu := hz.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_left₀ (sub_nonneg.mpr htotal) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt htop))
    (Real.sqrt_nonneg _))
  have hm := (mul_le_mul_of_nonneg_right (G.monomial_le K D ht) (hw t ht)).trans hu
  have h := mul_le_mul_of_nonneg_left hm (mul_nonneg (hQ0 I D) hcA)
  unfold B
  convert h using 1 <;> ring

theorem weighted_bound_wA (exterior : Bool) (A : Graph (n + 1) M) (hGA : (G.append A).Connected)
    {τ : Fin M → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hs : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (e : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) → (∀ i, t i ≤ L) →
      ∀ (σ : Equiv.Perm (Fin (m + 1))), Monotone (t ∘ σ) → ∀ j,
      (G.permEdges σ).WeightRank exterior (H + T) (σ.symm e) j →
      ‖Grassmann.coeff (Finset.univ.erase e) (G.wA a q t)‖ *
        (∏ i ∈ Finset.univ.erase e, t i) * timeWeight exterior (t ∘ σ) j ≤ C * Real.sqrt (t (σ 0)) := by
  classical
  choose Cs hCs0 hCs using fun (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) =>
    (G.permEdges σ).weighted_sector_bound exterior A (hGA.permEdges_append σ) hτ ha
      (G.rank_permEdges_of_tau_nonneg hs σ) (Prod.map σ.symm id ∘ q) hL (σ.symm e) j
  choose c hc using fun σ : Equiv.Perm (Fin (m + 1)) =>
    Grassmann.exists_coeff_map_perm σ (Finset.univ.erase (σ.symm e))
  let B := fun σ j => ‖c σ‖ * Cs σ j
  have hB (σ j) : 0 ≤ B σ j := mul_nonneg (norm_nonneg _) (hCs0 σ j)
  refine ⟨∑ σ, ∑ j, B σ j, Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun j _ =>
    hB σ j, fun t ht htop σ hm j hj => ?_⟩
  have hmap : (Finset.univ.erase (σ.symm e)).map σ.toEmbedding = Finset.univ.erase e := by
    ext x
    simp
  have hp := G.coeff_wA_permEdges σ a (Prod.map σ.symm id ∘ q) (t := t ∘ σ)
    (fun _ => ht _) (Finset.univ.erase (σ.symm e))
  have ht' : (fun i => (t ∘ σ) (σ.symm i)) = t := funext fun i => by simp
  have hq : Prod.map (⇑σ) id ∘ (Prod.map (⇑σ.symm) id ∘ q) = q :=
    funext fun _ => Prod.ext (σ.apply_symm_apply _) rfl
  rw [ht', hq] at hp
  have hsign : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)‖ = 1 := by
    rw [norm_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hbound := hCs σ j hj (t ∘ σ) (fun _ => ht _) hm (htop _)
  rw [hp, norm_mul, hsign, one_mul] at hbound
  have hle : B σ j ≤ ∑ σ', ∑ j', B σ' j' :=
    (Finset.single_le_sum (f := B σ) (fun j _ => hB σ j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun σ' => ∑ j', B σ' j')
        (fun σ' _ => Finset.sum_nonneg fun j _ => hB σ' j) (Finset.mem_univ σ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  rw [← hmap, hc σ, norm_mul, Finset.prod_map, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc]
  simpa only [B, mul_assoc, Equiv.coe_toEmbedding, Function.comp_def] using
    mul_le_mul_of_nonneg_left hbound (norm_nonneg (c σ))

theorem interior_sector_bound (A : Graph (n + 1) M) (hGA : (G.append A).Connected)
    {τ : Fin M → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hrank : ∀ N : ℕ, 1 ≤ N → N ≤ m + 1 →
      (H + T) * N + 1 ≤ (H + T) * (G.tree.filter fun i => i.val < N).card + N)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (e j : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ (G.RankGap (H + T) e j →
      ∀ t : Fin (m + 1) → ℝ, (∀ i, 0 < t i) → Monotone t → t (Fin.last m) ≤ L →
        ‖Grassmann.coeff (Finset.univ.erase e) (G.wA a q t)‖ *
          (∏ i ∈ Finset.univ.erase e, t i) * Real.sqrt (t j) ≤ C * Real.sqrt (t 0)) :=
  G.weighted_sector_bound false A hGA hτ ha hrank q hL e j

theorem interior_bound_wA (A : Graph (n + 1) M) (hGA : (G.append A).Connected)
    {τ : Fin M → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hs : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (e : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) → (∀ i, t i ≤ L) →
      ∀ (σ : Equiv.Perm (Fin (m + 1))), Monotone (t ∘ σ) → ∀ j,
      (G.permEdges σ).RankGap (H + T) (σ.symm e) j → ∀ i,
      ‖Grassmann.coeff (Finset.univ.erase e) (G.wA a q t)‖ *
        (∏ i ∈ Finset.univ.erase e, t i) * Real.sqrt (t (σ j)) ≤ C * Real.sqrt (t i) := by
  obtain ⟨C,hc,hb⟩ := G.weighted_bound_wA false A hGA hτ ha hs q hL e
  refine ⟨C,hc,fun t ht htop σ hm j hj i => ?_⟩
  have hmin : t (σ 0) ≤ t i := by simpa using hm (Fin.zero_le (σ.symm i))
  exact (hb t ht htop σ hm j hj).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmin) hc)

end Graph

variable (G : Graph n (m + 1)) {L : ℝ} {a : Form (Fin n → Space H T) (PosDir n H T)}

theorem Graph.interior_bound (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (e : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) → (∀ i, t i ≤ L) →
      ∀ (σ : Equiv.Perm (Fin (m + 1))), Monotone (t ∘ σ) → ∀ j,
      (G.lift.permEdges σ).RankGap (H + T) (σ.symm e) j → ∀ i,
      ‖Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q t)‖ *
        (∏ i ∈ Finset.univ.erase e, t i) * Real.sqrt (t (σ j)) ≤ C * Real.sqrt (t i) := by
  by_cases hs : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · obtain ⟨v, hv⟩ := ha.exists_enveloped
    obtain ⟨C, hc, hb⟩ := G.lift.interior_bound_wA (Graph.pin v) (hG.lift_append_pin v)
      (fun _ => one_pos) hv (G.tau_lift_nonneg hd hs) q hL e
    refine ⟨C, hc, fun t ht htop σ hm j hj i => ?_⟩
    simp only [Grassmann.coeff_univ_θ_mul_eq, G.wD_eq_wA, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    exact hb t ht htop σ hm j hj i
  · push Not at hs
    obtain ⟨S, hS, hneg⟩ := hs
    exact ⟨0, le_rfl, fun t ht _ _ _ _ _ _ => by simp [G.wD_eq_zero hd S hS hneg a q ht]⟩

open BoxTrace

theorem Graph.bound_marked (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (e : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ), 0 < c → c ≤ L → ∀ u ∈ cube (Fin m) L,
      ∀ i : Fin (m + 1), ‖face (G.wD a q) e c u‖ * (∏ j, u j) * Real.sqrt c ≤
        C * Real.sqrt (Fin.insertNth (α := fun _ => ℝ) e c u i) := by
  obtain ⟨C, hc, hb⟩ := G.interior_bound hG hd ha q hL e
  refine ⟨C, hc, fun c hp hcL u hu i => ?_⟩
  let t := Fin.insertNth (α := fun _ => ℝ) e c u
  have htop : ∀ j, t j ≤ L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨hcL, fun j => (hu j (Set.mem_univ j)).2⟩
  let σ := Tuple.sort t
  have h := hb t (insertNth_pos e hp fun j => (hu j (Set.mem_univ j)).1) htop
    σ (Tuple.monotone_sort t) (σ.symm e) (fun _ h1 h2 => False.elim (by omega)) i
  rw [σ.apply_symm_apply] at h
  simpa only [face, t, prod_erase_insertNth, Fin.insertNth_apply_same] using h

theorem Graph.continuousOn_face (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1)) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (face (G.wD a q) e c) (cube (Fin m) L) := by
  intro u hu
  have hi : Continuous fun u : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) e c u :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const continuous_id
  have h := (G.wD_diffAt hG ha q (insertNth_pos e hc fun j => (hu j (Set.mem_univ j)).1)
    (Finset.univ.erase e)).continuousAt
  unfold face
  simp only [Grassmann.coeff_univ_θ_mul_eq]
  exact ((h.comp (x := u) hi.continuousAt).const_mul _).continuousWithinAt

theorem Graph.faceIntegrable (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) :
    FaceIntegrable L (face (G.wD a q)) := by
  intro e c hc hcL
  obtain ⟨C, hC, hb⟩ := G.bound_marked hG hd ha q hL e
  let ρ := (-1 : ℝ) + 1 / (2 * ((m : ℝ) + 1))
  have hρ : -1 < ρ := lt_add_of_pos_right _ (by positivity)
  have hi := (integrableOn_prod_rpow_Ioc m hρ hL.le).const_mul (C * Real.sqrt c * c ^ ρ)
  refine hi.mono' ((G.continuousOn_face hG ha q e hc).aestronglyMeasurable
    (measurableSet_region _ _)) ((ae_restrict_iff' (measurableSet_region _ _)).mpr
      (.of_forall fun u hu => ?_))
  have ht := insertNth_pos e hc (fun j => (hu j (Set.mem_univ j)).1)
  have h := le_prod_rpow_of_forall_le_sqrt (norm_nonneg (face (G.wD a q) e c u))
    (mul_nonneg hC (Real.sqrt_nonneg c)) _ ht (fun i => ?_)
  · rw [Fin.prod_univ_succAbove _ e] at h
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
    simpa only [ρ, mul_assoc] using h
  · rw [Fin.prod_univ_succAbove _ e]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have h := mul_le_mul_of_nonneg_right (hb c hc hcL u hu i) (Real.sqrt_nonneg c)
    rw [mul_assoc _ (Real.sqrt c) (Real.sqrt c), Real.mul_self_sqrt hc.le] at h
    convert h using 1 <;> ring

theorem Graph.integrableOn_wD (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) :
    IntegrableOn (fun t => Grassmann.coeff Finset.univ (G.wD a q t)) (cube _ L) := by
  by_cases hs : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · obtain ⟨v, hv⟩ := ha.exists_enveloped
    rw [G.wD_eq_wA]
    exact G.lift.integrableOn_coeff_univ_wA (Graph.pin v) (hG.lift_append_pin v)
      (fun _ => one_pos) hv (G.tau_lift_nonneg hd hs) q hL
  · push Not at hs
    obtain ⟨S, hS, ht⟩ := hs
    refine (integrableOn_zero (μ := volume) (s := cube _ L)).congr_fun ?_
      (measurableSet_region _ _)
    intro t hu
    simp only [G.wD_eq_zero hd S hS ht a q (fun i => (hu i (Set.mem_univ _)).1), map_zero]

end HTProof

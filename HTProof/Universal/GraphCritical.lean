module

public import HTProof.Universal.GraphBoxTrace
public import HTProof.Universal.GraphCollisionRay
public import HTProof.Universal.GraphTightTime

/-!
# Elimination of proper collisions by the strict rank bound

Layer U, statement U8(d). At the first time outside the collision, the
square-root estimate gains a power of the scale unless the inner edges
saturate the rank inequality. Equality forces one tight vertex set.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} {L : ℝ} {x y : Fin (m + 1) → ℝ} {e : Fin (m + 1)}
  {a : Form (Fin n → Space H T) (PosDir n H T)}

variable (G : Graph n (m + 1))

/-- Remove the auxiliary pin and undo the permutation in the equality case. -/
theorem Graph.critical_of_prefix (hd : 0 < H + T)
    (hs : ∀ C, 2 ≤ Finset.card C → 0 ≤ G.tau H T C)
    {S : Finset (Fin (m + 1))} (hne : S.Nonempty)
    (σ : Equiv.Perm (Fin (m + 1))) (N : ℕ) (hp : ∀ i, σ i ∈ S ↔ i.val < N)
    (hc : (G.lift.permEdges σ).Critical H T (Finset.univ.filter fun i => i.val < N)) :
    G.Critical H T S := by
  classical
  obtain ⟨C, _, hτ, hsub, hall⟩ := hc
  let D := Finset.univ.filter fun v : Fin n => v.castSucc ∈ C
  have hmem (v : Fin n) : v ∈ D ↔ v.castSucc ∈ C := by simp [D]
  have hlen : (G.lift.edgeList C).length = (G.edgeList D).length := by
    refine congrArg List.length (List.filter_congr fun i _ => decide_eq_decide.mpr ?_)
    simp only [Graph.lift, hmem]
  have hcard : D.card ≤ C.card := by
    rw [← Finset.card_map (f := ⟨Fin.castSucc, Fin.castSucc_injective n⟩)]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    exact (hmem _).mp hw
  have hed (i) : i ∈ ((G.lift.permEdges σ).edgeList C).toFinset ↔
      σ i ∈ (G.edgeList D).toFinset := by
    simp only [List.mem_toFinset, Graph.mem_edgeList, hmem, Graph.permEdges, Graph.lift, Function.comp_apply]
  have hsub' : S ⊆ (G.edgeList D).toFinset := by
    intro i hi
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact (hed _).mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp j).mp hi⟩))
  obtain ⟨i, hi⟩ := hne
  have hends := (G.mem_edgeList D i).mp (List.mem_toFinset.mp (hsub' hi))
  have hD : 2 ≤ D.card :=
    Finset.one_lt_card.mpr ⟨_, hends.1, _, hends.2, G.src_ne_tgt i⟩
  refine ⟨D, hD, le_antisymm ?_ (hs D hD), hsub', ?_⟩
  · rw [Graph.tau_permEdges, Graph.tau, hlen] at hτ
    unfold Graph.tau
    have hc' : (D.card : ℤ) ≤ C.card := by exact_mod_cast hcard
    linarith [mul_le_mul_of_nonneg_left hc' (show 0 ≤ ((H + T : ℕ) : ℤ) by omega)]
  · intro hd2 i hi
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact (hp j).mpr (Finset.mem_filter.mp (hall hd2 ((hed j).mpr hi))).2

theorem Graph.gap_of_not_critical (hd : 0 < H + T)
    (hs : ∀ C, 2 ≤ Finset.card C → 0 ≤ G.tau H T C)
    {S : Finset (Fin (m + 1))} (hne : S.Nonempty) (hc : ¬G.Critical H T S)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1))
    (hj : j.val = (σ.symm e).val + 1) (hp : ∀ i, σ i ∈ S ↔ i.val < j.val) :
    (G.lift.permEdges σ).RankGap (H + T) (σ.symm e) j := by
  intro N hN hNj
  have h : N = j.val := by omega
  subst N
  by_contra! hlt
  apply hc
  refine G.critical_of_prefix hd hs hne σ j.val hp ?_
  have hs' : ∀ C, 2 ≤ Finset.card C → 0 ≤ (G.lift.permEdges σ).tau H T C := by
    intro C hC
    rw [Graph.tau_permEdges]
    exact G.tau_lift_nonneg hd hs C hC
  exact ((G.lift.permEdges σ).rank_and_critical hs' j.val (by omega) j.isLt.le).2 hd hlt

/-- A possible proper collision is the full edge set of an induced tight
subgraph, maximal by edge inclusion among such subgraphs. -/
def Graph.MaximalTight (H T : ℕ) (S : Finset (Fin (m + 1))) : Prop :=
  (∀ C, 2 ≤ Finset.card C → 0 ≤ G.tau H T C) ∧ S.Nonempty ∧
  (∃ C, 2 ≤ Finset.card C ∧ G.tau H T C = 0 ∧ S = (G.edgeList C).toFinset) ∧
  ∀ D, 2 ≤ Finset.card D → G.tau H T D = 0 → S ⊆ (G.edgeList D).toFinset →
    (G.edgeList D).toFinset ⊆ S

private theorem Graph.mark_choice (hs : ∀ C, 2 ≤ Finset.card C → 0 ≤ G.tau H T C)
    {S : Finset (Fin (m + 1))} (he : e ∈ S) (hc : ¬G.MaximalTight H T S)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ f, ((f = e ∧ ¬G.Critical H T S) ∨ f ∉ S) ∧ ∀ t : Fin (m + 1) → ℝ, (∀ i, 0 < t i) →
      ‖Grassmann.coeff Finset.univ (Grassmann.θ f * G.wD a q t)‖ *
        (∏ l ∈ Finset.univ.erase f, t l) =
      ‖Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q t)‖ *
        (∏ l ∈ Finset.univ.erase e, t l) := by
  by_cases h : G.Critical H T S
  · have hex : ∃ D, 2 ≤ Finset.card D ∧ G.tau H T D = 0 ∧ S ⊆ (G.edgeList D).toFinset ∧
        ¬ (G.edgeList D).toFinset ⊆ S := by
      by_contra! hmax
      obtain ⟨C, hC, hτ, hsub, _⟩ := h
      exact hc ⟨hs, ⟨e, he⟩, ⟨C, hC, hτ, hsub.antisymm (hmax C hC hτ hsub)⟩, hmax⟩
    obtain ⟨D, hD, hτ, hsub, hbad⟩ := hex
    obtain ⟨f, hf, hf'⟩ := Finset.not_subset.mp hbad
    exact ⟨f, Or.inr hf', fun _ ht => G.tight_norm hD hτ (List.mem_toFinset.mp hf)
      (List.mem_toFinset.mp (hsub he)) a q ht⟩
  · exact ⟨e, Or.inl ⟨rfl, h⟩, fun _ _ => rfl⟩

/-- Either the inner block has a strict rank inequality or the mark can
be transferred to an exterior edge. Both give square-root decay. -/
theorem Graph.tendsto_ray_of_not_maximal (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (hv : Valid L x y)
    (he : e ∈ zeros x) (hproper : zeros x ≠ Finset.univ) (hc : ¬G.MaximalTight H T (zeros x))
    {u : Fin m → ℝ} (hu : u ∈ ratios x y e) :
    Tendsto (fun r => ray (face (G.wD a q)) x e r u) (𝓝[>] 0) (𝓝 0) := by
  by_cases hs : ∀ S, 2 ≤ Finset.card S → 0 ≤ G.tau H T S
  case neg =>
    push Not at hs
    obtain ⟨S, hS, hneg⟩ := hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hL] with r hr
    have hv' := rescale_mem hv hr.1 hr.2 hu
    have hz := G.wD_eq_zero hd S hS hneg a q
      (insertNth_pos e hr.1 fun i => (hv' i (Set.mem_univ _)).1)
    simp [ray, face, hz]
  obtain ⟨f, hf, hmark⟩ := G.mark_choice hs he hc a q
  obtain ⟨η, hη, _, hηx⟩ := hv.exists_floor
  obtain ⟨C, _, hb⟩ := G.interior_bound hG hd ha q hL f
  have hprod : 0 < ∏ j, u j := Finset.prod_pos fun i _ =>
    (ratios_subset hv e hu i (Set.mem_univ _)).1
  have hsq : Tendsto (fun r : ℝ => C * Real.sqrt r / ((∏ j, u j) * Real.sqrt η))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).const_mul C).div_const
      ((∏ j, u j) * Real.sqrt η)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Ioc_mem_nhdsGT hL, Ioo_mem_nhdsGT hη] with r hr hr'
  let v := rescale (x ∘ e.succAbove) r u
  let t := Fin.insertNth (α := fun _ => ℝ) e r v
  have hv' : v ∈ cube (Fin m) L := rescale_mem hv hr.1 hr.2 hu
  have ht : ∀ i, 0 < t i := insertNth_pos e hr.1 fun i => (hv' i (Set.mem_univ _)).1
  obtain ⟨σ, j, hm, hj, hlow, hp⟩ := sort_ray he hproper hηx hr.1 hr'.2 hu
  have htop : ∀ i, t i ≤ L := by
    rw [Fin.forall_iff_succAbove e]
    simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨hr.2, fun i => (hv' i (Set.mem_univ _)).2⟩
  obtain ⟨l, hl, hgap⟩ : ∃ l, η ≤ t (σ l) ∧
      (G.lift.permEdges σ).RankGap (H + T) (σ.symm f) l := by
    rcases hf with ⟨rfl, hnc⟩ | hout
    · exact ⟨j, hlow, G.gap_of_not_critical hd hs ⟨_, he⟩ hnc σ j hj hp⟩
    · have hle : j ≤ σ.symm f := by
        apply le_of_not_gt
        intro hlt
        have h := (hp (σ.symm f)).mpr hlt
        rw [σ.apply_symm_apply] at h
        exact hout h
      exact ⟨σ.symm f, hlow.trans (hm hle), fun _ h1 h2 => False.elim (by omega)⟩
  have h := hb t ht htop σ hm l hgap e
  rw [hmark t ht] at h
  rw [le_div_iff₀ (mul_pos hprod (Real.sqrt_pos.mpr hη)), ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl)
    (mul_nonneg (norm_nonneg _) hprod.le)) ?_
  rw [norm_ray_prod _ _ _ hr.1]
  simpa only [face, t, v, prod_erase_insertNth, Fin.insertNth_apply_same] using h

theorem Graph.tendsto_inner_of_not_maximal (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (hv : Valid L x y) (hproper : zeros x ≠ Finset.univ) (hc : ¬G.MaximalTight H T (zeros x)) :
    Tendsto (inner (face (G.wD a q)) x y) (𝓝[>] 0) (𝓝 0) := by
  simpa using G.tendsto_inner_of_ray hG hd ha q hL hv (fun _ _ => 0)
    (fun _ he _ hu => G.tendsto_ray_of_not_maximal hG hd ha q hL hv he hproper hc hu)

noncomputable def Graph.properBlocks (H T : ℕ) : Finset (Finset (Fin (m + 1))) := by
  classical
  exact (Finset.univ.erase Finset.univ).filter (G.MaximalTight H T)

theorem Graph.mem_properBlocks (S : Finset (Fin (m + 1))) :
    S ∈ G.properBlocks H T ↔ S ≠ Finset.univ ∧ G.MaximalTight H T S := by
  classical
  simp [Graph.properBlocks]

section Fixed

variable (F : Graph (n + 1) (m + 1))
  {b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

/-- To identify the fixed-scale flux it suffices to evaluate the proper
maximal tight blocks, on boxes with all exterior times away from zero. -/
theorem Graph.lowerFlux_of_maximal (hF : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L)
    (f : ∀ S : Finset (Fin (m + 1)), Density S)
    (hf : ∀ S ∈ F.properBlocks H T, IntegrableOn (f S) (cube _ L))
    (htrace : ∀ x y, Valid L x y → zeros x ∈ F.properBlocks H T →
      Tendsto (inner (face (F.wD b q)) x y) (𝓝[>] 0)
        (𝓝 (mass (zeros x) (f (zeros x)) x y))) :
    F.lowerFlux b q L = F.wholeTerm b q +
      ∑ S ∈ F.properBlocks H T, ∫ t in cube (↥(Sᶜ)) L, f S t := by
  classical
  let g : ∀ S : Finset (Fin (m + 1)), Density S :=
    fun S => if S ∈ F.properBlocks H T then f S else 0
  have hg (S) : IntegrableOn (g S) (cube _ L) := by
    unfold g
    split
    · exact hf S (by assumption)
    · exact integrableOn_zero
  have hg0 : g ∅ = 0 := by
    have h : ∅ ∉ F.properBlocks H T := fun h =>
      Finset.not_nonempty_empty ((F.mem_properBlocks _).mp h).2.2.1
    simp [g, h]
  have ht : ∀ x y, Valid L x y → (zeros x).Nonempty → zeros x ≠ Finset.univ →
      Tendsto (inner (face (F.wD b q)) x y) (𝓝[>] 0)
        (𝓝 (mass (zeros x) (g (zeros x)) x y)) := by
    intro x y hv _ hne
    by_cases h : zeros x ∈ F.properBlocks H T
    · simpa only [g, ite_eq_left h] using htrace x y hv h
    · have hnc : ¬F.MaximalTight H T (zeros x) := fun hc =>
        h ((F.mem_properBlocks _).mpr ⟨hne, hc⟩)
      simpa [g, h, mass] using F.tendsto_inner_of_not_maximal hF hd ha q hL hv hne hnc
  rw [F.lowerFlux_of_traces hF hd ha q hL g hg hg0 ht]
  congr 1
  conv_rhs => rw [Graph.properBlocks, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne := (Finset.mem_erase.mp hS).1
  by_cases h : F.MaximalTight H T S <;> simp [g, Graph.mem_properBlocks, h, hne]

theorem Graph.properBlocks_empty_of_laman (hl : F.Laman H T) :
    F.properBlocks H T = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
  obtain ⟨hne, _, _, ⟨C, hC, _⟩, hmax⟩ := (F.mem_properBlocks _).mp hS
  have hfull : (F.edgeList Finset.univ).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by simp [Graph.mem_edgeList]
  apply hne
  apply Finset.eq_univ_of_forall
  have h := hmax Finset.univ (hC.trans (Finset.card_le_univ C) |>.trans_eq
    Finset.card_univ.symm) hl.1 (by rw [hfull]; exact Finset.subset_univ _)
  rw [hfull] at h
  exact fun i => h (Finset.mem_univ _)

theorem Graph.lowerFlux_laman (hF : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (hl : F.Laman H T) (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) :
    F.lowerFlux b q L = diagonalAction b (F.momentumPoly T q) := by
  have h := F.properBlocks_empty_of_laman hl
  rw [F.lowerFlux_of_maximal hF hd ha q hL (fun _ => 0) (by simp [h]) (by simp [h])]
  simp [h, Graph.wholeTerm, hl]

/-- **U8(d) for a Laman graph, at every fixed positive upper time.**
There are no proper terms. The polynomial represents the specified shift
coefficient of I, and acts on the test data before diagonal restriction. -/
theorem Graph.u8d_laman (hF : F.Connected) (hd : 0 < H + T) (ha : IsTestData b)
    (hl : F.Laman H T) (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) ∧
      (∀ lam : Fin n → Fin H → ℂ, F.I T lam 0 q = MvPolynomial.eval (fun i => lam i.1 i.2) P) ∧
      Integrable (diagonalIntegrand P b) volume ∧
      Tendsto (fun ε : ℝ => ∑ e, F.boxFaceD b q ε L e ε) (𝓝[>] 0)
        (𝓝 ((-1 : ℂ) ^ ((H + T) * ((H + T) * n)) * ∫ z, diagonalIntegrand P b z)) := by
  obtain ⟨P, hP, he, _⟩ := F.tendsto_lowerFlux_I hF hd ha hl q
  obtain ⟨hi, h⟩ := diagonalAction_integral ha P
  refine ⟨P, hP, he, hi, ?_⟩
  rw [← h, ← F.momentumPoly_eq T q he, ← F.lowerFlux_laman hF hd ha hl q hL,
    F.lowerFlux_eq hF hd ha q hL]
  exact F.tendsto_lowerFaces hF hd ha q hL

end Fixed

end HTProof

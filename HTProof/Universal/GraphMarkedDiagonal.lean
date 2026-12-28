module

public import HTProof.Universal.GraphFixedExterior

/-!
# Exact identification of the position differentials on a marked block

Layer U, statement U8(d). The time differential on the marked face
completes the inner propagators to the dimension of the relative space.
Every additional relative differential therefore wedges to zero, at
arbitrary positive times and before integration over the positions.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory

variable {n m H T k : ℕ} {C : Finset (Fin n)} {e : Fin m}
  (G : Graph n m) {p : GraphSpace n m H T}

/-- All relative position differentials annihilate the marked product.
The induced edges may be interleaved with other edges. -/
theorem marked_relative_zero (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0)
    (he : e ∈ G.edgeList C) (hp : ∀ i, 0 < p.2 i)
    {v w : Fin n} (hv : v ∈ C) (hw : w ∈ C) (c : Fin H ⊕ₗ Fin T)
    (z : Fin m → Fin H → ℂ) {l : List (Fin m)} (hs : (G.edgeList C).Sublist l) :
    Grassmann.θ (GraphDir.time e) *
      ((Grassmann.θ (GraphDir.pos v c) - Grassmann.θ (GraphDir.pos w c)) *
      (l.map fun i => propagatorAlong (graphFrame n m H T) (G.edgeMap i) (z i)).prod p) = 0 := by
  let V := fun i => vecsAlong (graphFrame n m H T) (G.edgeMap i) p
  let W := G.subspace (H := H) (T := T) C v
  let u : GraphDir n m H T → ℂ := posVec v c - posVec w c
  have hsub : (timeVec e :: u :: (G.edgeList C).flatMap V).Sublist
      (timeVec e :: u :: l.flatMap V) := by
    rw [List.flatMap_def, List.flatMap_def]
    exact (((hs.map _).flatten).cons_cons _).cons_cons _
  have hdim : Module.finrank ℂ W < (timeVec e :: u :: (G.edgeList C).flatMap V).length := by
    have hc : (C.card - 1) * (H + T) + (G.edgeList C).length =
        (H + T) * (G.edgeList C).length + 1 := by
      unfold tau at hτ
      zify [show 1 ≤ C.card by omega]
      push_cast at hτ
      linarith
    have h := G.finrank_subspace_le (H := H) (T := T) C hv
    rw [hc] at h
    simpa [V, W, List.length_flatMap, vecsAlong_length, mul_comm] using Nat.lt_succ_of_le h
  have hmem : ∀ x ∈ timeVec e :: u :: (G.edgeList C).flatMap V, x ∈ W := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact G.timeVec_mem C v he
    rcases List.mem_cons.mp hx with rfl | hx
    · exact G.posVec_sub_mem C v hv hw c
    obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
    have hends := (G.mem_edgeList C i).mp hi
    have hm := G.timeVec_mem (H := H) (T := T) C v hi
    have hpos := G.posVec_sub_mem (H := H) (T := T) C v hends.1 hends.2
    simp only [V, vecsAlong, List.mem_append, List.mem_ofFn] at hxi
    rcases hxi with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [G.symVec_yD]
      exact W.add_mem (W.smul_mem _ (W.smul_mem _ hm)) (W.smul_mem _ (hpos _))
    · rw [G.symVec_sD]
      exact W.add_mem (W.smul_mem _ (W.smul_mem _ hm)) (W.smul_mem _ (hpos _))
  have hzero := Grassmann.prod_map_ι_eq_zero_of_sublist hsub W hmem hdim
  rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons] at hzero
  simp only [timeVec, u, posVec, V] at hzero
  rw [prod_propagatorAlong_apply _ _ _ _ (fun i _ => hp i), mul_smul_comm, mul_smul_comm,
    Grassmann.θ, Grassmann.θ, Grassmann.θ, ← map_sub, hzero, smul_zero]

/-- Replace every odd differential inside C by the corresponding
differential at the root, leaving the coefficient functions untouched. -/
def foldPosition (C : Finset (Fin n)) (root : Fin n) (j : PosDir n H T) : PosDir n H T :=
  toLex (if (ofLex j).1 ∈ C then root else (ofLex j).1, (ofLex j).2)

theorem marked_identify (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0)
    (he : e ∈ G.edgeList C) (hp : ∀ i, 0 < p.2 i) {root : Fin n} (hr : root ∈ C)
    (z : Fin m → Fin H → ℂ) {l : List (Fin m)} (hs : (G.edgeList C).Sublist l)
    (A : Grassmann (PosDir n H T)) :
    let B := (l.map fun i => propagatorAlong (graphFrame n m H T) (G.edgeMap i) (z i)).prod p
    Grassmann.θ (GraphDir.time e) * (posEmbed A * B) =
      Grassmann.θ (GraphDir.time e) * (posEmbed (Grassmann.identify (foldPosition C root) A) * B) := by
  intro B
  let M := LinearMap.mulLeft ℂ (Grassmann.θ (GraphDir.time e : GraphDir n m H T)) ∘ₗ
    (LinearMap.mulRight ℂ B ∘ₗ posEmbed.toLinearMap)
  apply Grassmann.monomial.repr.injective
  ext K
  change (Grassmann.coeff K ∘ₗ M) A =
    (Grassmann.coeff K ∘ₗ M) (Grassmann.identify (foldPosition C root) A)
  refine Grassmann.apply_identify _ _ ?_ A
  intro x j
  have h : Grassmann.θ (GraphDir.time e) * (posEmbed (Grassmann.θ j) * B) =
      Grassmann.θ (GraphDir.time e) * (posEmbed (Grassmann.θ (foldPosition C root j)) * B) := by
    by_cases hj : (ofLex j).1 ∈ C
    · rw [posEmbed_θ, posEmbed_θ, ← sub_eq_zero, ← mul_sub, ← sub_mul]
      simpa only [foldPosition, ite_eq_left hj, B, GraphDir.pos, Prod.mk.eta, toLex_ofLex] using
        G.marked_relative_zero hC hτ he hp hj hr (ofLex j).2 z hs
    · simp [foldPosition, hj]
  simp only [M, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, map_mul, mul_assoc]
  rw [← mul_assoc, ← mul_assoc (Grassmann.θ _) (posEmbed x), Grassmann.θ_mul _ (posEmbed x),
    mul_assoc, mul_assoc, h]

/-- Lift the quotient differentials back along the section sending the
contracted vertex to root. -/
noncomputable def sectionVertex (C : Finset (Fin n)) (root : Fin n) :
    Fin (Cᶜ.card + 1) → Fin n :=
  Fin.lastCases root fun i => (outerVertex C i).val

theorem section_collapse (C : Finset (Fin n)) (root v : Fin n) :
    sectionVertex C root (collapse C v) = if v ∈ C then root else v := by
  by_cases h : v ∈ C <;> simp [sectionVertex, collapse, h]

theorem identify_eq_pull (C : Finset (Fin n)) (root : Fin n) :
    Grassmann.identify (foldPosition (H := H) (T := T) C root) =
      (partialPull (sectionVertex C root)).comp (partialPull (collapse C)) := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
  change Grassmann.identify _ (Grassmann.θ j) =
    partialPull _ (partialPull _ (Grassmann.θ j))
  rw [Grassmann.identify_θ, partialPull_θ, partialPull_θ, foldPosition]
  simp [section_collapse]

theorem marked_test_eq (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0)
    (he : e ∈ G.edgeList C) (hp : ∀ i, 0 < p.2 i)
    {a b : Form (Fin n → Space H T) (PosDir n H T)}
    (hab : partialPull (collapse C) (a p.1) = partialPull (collapse C) (b p.1))
    (z : Fin m → Fin H → ℂ) :
    Grassmann.θ (GraphDir.time e) * G.testForm a z p =
    Grassmann.θ (GraphDir.time e) * G.testForm b z p := by
  have hr := ((G.mem_edgeList C _).mp he).1
  simp only [testForm, Pi.mul_apply, List.ofFn_eq_map]
  rw [G.marked_identify hC hτ he hp hr z List.filter_sublist (a p.1),
    G.marked_identify hC hτ he hp hr z List.filter_sublist (b p.1),
    identify_eq_pull, AlgHom.comp_apply, AlgHom.comp_apply, hab]

theorem marked_coeff_eq (F : Graph n (m + 1)) (hC : 2 ≤ C.card) (hτ : F.tau H T C = 0)
    {i : Fin (m + 1)} (hi : i ∈ F.edgeList C)
    {a b : Form (Fin n → Space H T) (PosDir n H T)}
    (hab : ∀ x, partialPull (collapse C) (a x) = partialPull (collapse C) (b x))
    (q : Fin k → Fin (m + 1) × Fin H) {t : Fin (m + 1) → ℝ} (ht : ∀ j, 0 < t j) :
    Grassmann.coeff Finset.univ (Grassmann.θ i * F.wD a q t) =
    Grassmann.coeff Finset.univ (Grassmann.θ i * F.wD b q t) := by
  rw [wD, wD, fibreIntegral_eq_fibre, fibreIntegral_eq_fibre, Form.fibre, Form.fibre,
    marked_integral, marked_integral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h := F.marked_test_eq hC hτ hi (p := (x,t)) ht (a := a) (b := b) (hab x) 0
  simp only [time_fibre, mul_smul_comm, h]

end HTProof.Graph

namespace HTProof

variable {n r H T : ℕ}

theorem positionWord_sum_mul {ι : Type} (s : Finset ι) (f : ι → (Fin n → Space H T) → ℂ)
    (c : ι → ℂ) (hf : ∀ i, BoundedDerivs (f i)) (l : List (Fin n × Fin H)) (x) :
    positionWord l (fun y => ∑ i ∈ s, f i y * c i) x =
      ∑ i ∈ s, positionWord l (f i) x * c i := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    have hdiff (i) (y) := ((hf i).1.differentiable (by simp)) y
    have hd : wirt j.1 j.2 (fun y => ∑ i ∈ s, f i y * c i) =
        fun y => ∑ i ∈ s, wirt j.1 j.2 (f i) y * c i := by
      funext y
      simp only [wirt_eq]
      rw [Frame.deriv_sum _ _ _ (fun i y => f i y * c i) (fun i _ => (hdiff i y).mul_const _)]
      exact Finset.sum_congr rfl fun i _ => Frame.deriv_mul_const _ _ (hdiff i y) _
    simp only [positionWord, List.foldl_cons, hd]
    exact ih (fun i => wirt j.1 j.2 (f i)) fun i => by rw [wirt_eq]; exact (hf i).frameDeriv _ _

/-- The scalar coefficient of the pulled-back jet can be differentiated
after identifying odd symbols, still before identifying positions. -/
theorem coeff_partialJet {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : IsTestData a)
    (ρ : Fin n → Fin r) (l : List (Fin n × Fin H)) (x) (J) :
    Grassmann.coeff J (partialJet ρ l a x) =
      positionWord l (fun y => Grassmann.coeff J (partialPull ρ (a y))) (x ∘ ρ) := by
  have he : (fun y => Grassmann.coeff J (partialPull ρ (a y))) = fun y =>
      ∑ I, Form.coeff I a y * Grassmann.coeff J (partialPull ρ (Grassmann.monomial I)) := by
    funext y
    conv_lhs => rw [Form.eq_sum_coeff a y]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, positionWord_sum_mul Finset.univ (fun I => Form.coeff I a)
    (fun I => Grassmann.coeff J (partialPull ρ (Grassmann.monomial I)))
    (fun I => ⟨ha.1 I, ha.2.1 I⟩)]
  simp only [partialJet, map_sum, map_smul, smul_eq_mul]

end HTProof

namespace HTProof.Graph

open MeasureTheory Complex Filter Topology BoxTrace

variable {n m H T k : ℕ} {C : Finset (Fin n)}
  {a b : Form (Fin n → Space H T) (PosDir n H T)}

theorem collisionTimes_pos {S : Finset (Fin (m + 1))} (e : ↥S) {r : ℝ} (hr : 0 < r)
    {τ : ↥(Sᶜ) → ℝ} (hτ : ∀ i, 0 < τ i) {u : ↥(S.erase e.val) → ℝ}
    (hu : u ∈ cube _ 1) (i) : 0 < collisionTimes e r τ u i := by
  unfold collisionTimes
  split
  · split
    · exact hr
    · exact mul_pos hr (hu _ (Set.mem_univ _)).1
  · exact hτ _

theorem fixedExterior_eq_of_pull (F : Graph n (m + 1))
    (hC : 2 ≤ C.card) (ht : F.tau H T C = 0)
    (hab : ∀ x, partialPull (collapse C) (a x) = partialPull (collapse C) (b x))
    (q : Fin k → Fin (m + 1) × Fin H) {τ : ↥((F.edgeSet C)ᶜ) → ℝ} (hτ : ∀ i, 0 < τ i)
    {r : ℝ} (hr : 0 < r) :
    F.fixedExterior a q (F.edgeSet C) τ r = F.fixedExterior b q (F.edgeSet C) τ r := by
  refine Finset.sum_congr rfl fun e _ =>
    setIntegral_congr_fun (measurableSet_region _ _) fun u hu => ?_
  rw [F.marked_coeff_eq hC ht (List.mem_toFinset.mp e.prop) hab q (collisionTimes_pos e hr hτ hu)]

theorem insertion_eq_of_pull (G : Graph n m)
    (ha : IsTestData a) (hb : IsTestData b)
    (hab : ∀ x, partialPull (collapse C) (a x) = partialPull (collapse C) (b x))
    (q : Fin k → Fin m × Fin H) (sign : ℂ) :
    G.insertion C ha q sign = G.insertion C hb q sign := by
  have he (l) : partialJet (collapse C) l a = partialJet (collapse C) l b := by
    funext x
    apply Grassmann.monomial.repr.injective
    ext J
    change Grassmann.coeff J _ = Grassmann.coeff J _
    rw [coeff_partialJet ha, coeff_partialJet hb]
    simp only [hab]
  unfold insertion
  refine List.map_congr_left fun w _ => ?_
  unfold applyOperatorWord
  congr 1
  exact he _

theorem fixedExteriorInsertion_iff (F : Graph (n + 1) (m + 1)) {C : Finset (Fin (n + 1))}
    {a b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
    (ha : IsTestData a) (hb : IsTestData b)
    (hc : C ∈ F.properLamanSets H T)
    (hab : ∀ x, partialPull (collapse C) (a x) = partialPull (collapse C) (b x))
    (q : Fin k → Fin (m + 1) × Fin H) :
    F.FixedExteriorInsertion ha q C ↔ F.FixedExteriorInsertion hb q C := by
  obtain ⟨_, hne, hl⟩ := F.mem_properLamanSets.mp hc
  have ht := (F.tau_induced_univ C).symm.trans hl.1
  unfold FixedExteriorInsertion
  rw [F.insertion_eq_of_pull ha hb hab]
  refine forall_congr' fun τ => forall_congr' fun hτ => tendsto_congr' ?_
  exact eventually_nhdsWithin_of_forall fun _ hr =>
    F.fixedExterior_eq_of_pull (F.card_ge_two hne) ht hab q hτ hr

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Complex Filter Topology BoxTrace

variable {n m H T k : ℕ} {C : Finset (Fin (n + 1))}
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
  (F : Graph (n + 1) (m + 1))

theorem wD_zero_test {r s : ℕ} (G : Graph r s) (T : ℕ) (q : Fin k → Fin s × Fin H) :
    G.wD (T := T) 0 q = 0 := by
  funext t
  simp [wD, testForm, fibreIntegral, Grassmann.integral]

/-- If the odd pullback already vanishes, the insertion and
the marked density vanish separately, even at finite collision radius. -/
theorem fixedExteriorInsertion_of_zero_pull (ha : IsTestData a)
    (hc : C ∈ F.properLamanSets H T)
    (hz : ∀ x, partialPull (collapse C) (a x) = 0) (q : Fin k → Fin (m + 1) × Fin H) :
    F.FixedExteriorInsertion ha q C := by
  intro τ hτ
  have hjet (l) : partialJet (collapse C) l a = 0 := by
    funext x
    apply Grassmann.monomial.repr.injective
    ext J
    change Grassmann.coeff J _ = Grassmann.coeff J 0
    rw [coeff_partialJet ha]
    simp only [hz, map_zero]
    exact positionWord_zero (Filter.Eventually.of_forall fun _ => rfl) _
  have hq : F.quotientDensity C (F.insertion C ha q (F.insertionSign C (H + T))) τ = 0 := by
    unfold quotientDensity insertionDensity insertion
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    simp [applyOperatorWord, hjet, wD_zero_test]
  obtain ⟨_, hne, hl⟩ := F.mem_properLamanSets.mp hc
  have ht := (F.tau_induced_univ C).symm.trans hl.1
  rw [hq]
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  rw [F.fixedExterior_eq_of_pull (F.card_ge_two hne) ht (a := a) (b := 0)
    (fun x => by simp [hz]) q hτ hr]
  simp [fixedExterior, wD_zero_test]

end HTProof.Graph

namespace HTProof.Graph

open MeasureTheory Filter Topology

variable {n m H T k : ℕ} {C : Finset (Fin (n + 1))}
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
  (F : Graph (n + 1) (m + 1))

/-- Projection of the odd generators only. The scalar coefficients still
depend on all the positions of the uncontracted graph. -/
noncomputable def rootTest (C : Finset (Fin n)) (root : Fin n)
    (a : Form (Fin n → Space H T) (PosDir n H T)) : Form (Fin n → Space H T) (PosDir n H T) :=
  fun x => Grassmann.identify (foldPosition C root) (a x)

theorem rootTest_regular (ha : IsTestData a) (root : Fin (n + 1)) :
    IsTestData (rootTest C root a) := by
  let P := Grassmann.identify (foldPosition (H := H) (T := T) C root)
  have hbd (J) : BoundedDerivs (Form.coeff J (rootTest C root a)) := by
    have he : Form.coeff J (rootTest C root a) = fun y =>
        ∑ I, Grassmann.coeff J (P (Grassmann.monomial I)) * Form.coeff I a y := by
      funext y
      change Grassmann.coeff J (P (a y)) = _
      conv_lhs => rw [Form.eq_sum_coeff a y]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [he]
    exact BoundedDerivs.sum _ _ fun I _ => BoundedDerivs.const_mul ⟨ha.1 I, ha.2.1 I⟩ _
  obtain ⟨v, K, hK, hv⟩ := ha.2.2
  exact ⟨fun J => (hbd J).1, fun J => (hbd J).2, v, K, hK,
    fun y hy => by simp [rootTest, hv y hy]⟩

theorem pull_rootTest {root : Fin (n + 1)} (hr : root ∈ C) (x) :
    partialPull (collapse C) (rootTest C root a x) = partialPull (collapse C) (a x) := by
  have he : (partialPull (H := H) (T := T) (collapse C)).comp
      (Grassmann.identify (foldPosition C root)) = partialPull (collapse C) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ _).ext fun j => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change partialPull _ (Grassmann.identify _ (Grassmann.θ j)) = partialPull _ (Grassmann.θ j)
    rw [Grassmann.identify_θ, partialPull_θ, partialPull_θ]
    by_cases h : (ofLex j).1 ∈ C
    · simp [foldPosition, h, (collapse_last C root).mpr hr, (collapse_last C _).mpr h]
    · simp [foldPosition, h]
  exact DFunLike.congr_fun he (a x)

theorem rootTest_idem {root : Fin (n + 1)} (hr : root ∈ C) :
    rootTest C root (rootTest C root a) = rootTest C root a := by
  funext x
  change Grassmann.identify (foldPosition C root) (rootTest C root a x) =
    Grassmann.identify (foldPosition C root) (a x)
  rw [identify_eq_pull, AlgHom.comp_apply, AlgHom.comp_apply, pull_rootTest hr]

/-- It suffices to calculate the fixed-exterior limit for tests in the
image of the odd projection at the last inner vertex. -/
theorem u8d_of_root_tests (hg : F.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H)
    (ht : ∀ C ∈ F.properLamanSets H T, (F.contract C).Sparse H T →
      ∀ hC : C.Nonempty, ∀ b : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T),
        ∀ hb : IsTestData b, rootTest C (C.max' hC) b = b → b ≠ 0 →
          F.FixedExteriorInsertion hb q C)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => ∑ e, F.boxFaceD a q ε L e ε) (𝓝[>] 0)
      (𝓝 (F.wholeTerm a q + ∑ C ∈ F.properLamanSets H T,
        (F.contract C).insertionAmplitude (F.insertion C ha q (F.insertionSign C (H + T))) L)) := by
  refine F.u8d_of_fixedExterior hg hd ha q (fun C hc hq => ?_) hL
  have h2 := F.card_ge_two (F.mem_properLamanSets.mp hc).2.1
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  have hr := C.max'_mem hC
  by_cases hz : rootTest C (C.max' hC) a = 0
  · apply F.fixedExteriorInsertion_of_zero_pull ha hc
    intro x
    rw [← pull_rootTest hr, hz, Pi.zero_apply, map_zero]
  · have hb := rootTest_regular (C := C) ha (C.max' hC)
    exact (F.fixedExteriorInsertion_iff hb ha hc (pull_rootTest hr) q).mp
      (ht C hc hq hC _ hb (rootTest_idem hr) hz)

end HTProof.Graph

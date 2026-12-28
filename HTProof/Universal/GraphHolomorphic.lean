module

public import HTProof.Universal.GraphLoopVanish

/-!
# Forms of graphs without topological directions

Layer U of `SPEC.md`, for statement U6. No field appears here.

For `T = 0` the form `ω_Γ(λ, z)` of every connected graph is explicit at positive times. Under the
integral over the positions the function `y_e^a` of an edge becomes the current `J_e^a` through the
edge, which is a number that depends on the times and on `λ`. Then

  `t_e dy_e^a = dx̄^a_(e(0)) - dx̄^a_(e(1)) - J_e^a dt_e`   (`Graph.flowForm`),

and the form is a Gaussian integral over the positions times the integral over their differentials
of the ordered product of all `dy_e^a` (`Graph.omegaD_flow`). The currents satisfy Kirchhoff's laws
(`Graph.edgeCurrent_laws`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graph

open MeasureTheory

variable {n m H T k : ℕ}

/-- The slots of a graph without topological directions, in their order: the pairs of an edge and a
holomorphic coordinate. The pairs of a vertex and a holomorphic coordinate are listed in the same
way. -/
abbrev holSlots (m H : ℕ) : List (Fin m × Fin H) :=
  (List.finRange m).flatMap fun e => (List.finRange H).map (Prod.mk e)

theorem mem_holSlots (p : Fin m × Fin H) : p ∈ holSlots m H := by
  simp [holSlots, Prod.ext_iff]

theorem prod_holSlots (f : Fin m × Fin H → ℂ) : ((holSlots m H).map f).prod = ∏ p, f p := by
  have hn : (holSlots m H).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  rw [← List.prod_toFinset _ hn]
  exact Finset.prod_congr (by ext p; simp) fun _ _ => rfl

theorem holSlots_succ : holSlots (m + 1) H = (holSlots m H).map (Prod.map Fin.castSucc id) ++
    (List.finRange H).map (Prod.mk (Fin.last m)) := by
  simp [holSlots, List.finRange_succ_last, List.flatMap_append, List.map_flatMap, List.flatMap_map,
    Function.comp_def]

theorem slotList_holSlots : slotList m H 0 = (holSlots m H).map fun p => (p.1, Sum.inl p.2) := by
  simp [slotList, compList, List.map_flatMap, Function.comp_def]

theorem posList_holSlots : (GraphDir.posList : List (GraphDir n m H 0)) =
    (holSlots n H).map fun p => GraphDir.pos p.1 (Sum.inlₗ p.2) := by
  simp [GraphDir.posList, List.map_flatMap, List.ofFn_eq_map, Function.comp_def]

/-- The one-form `t_e dy_e^a = dx̄^a_(e(0)) - dx̄^a_(e(1)) - J_e^a dt_e`, with a number `J_e^a` in
place of the function `y_e^a`. -/
def flowForm (G : Graph (n + 1) m) (J : Fin m → Fin H → ℂ) (p : Fin m × Fin H) :
    GraphDir n m H 0 → ℂ :=
  G.posE p.1 (Sum.inl p.2) - J p.1 p.2 • timeVec p.1

/-- **The form of a graph without topological directions**, at positive Schwinger times: the
Gaussian integral times the ordered product of the one-forms `dy_e^a`, integrated over the
differentials of the positions, with the currents in place of the functions `y_e^a`. The factor
`shiftWeight` contains the shifts `z` and the derivatives `q` along them. -/
theorem omegaD_flow {G : Graph (n + 1) m} (hG : G.Connected) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B) : G.omegaD 0 lam z q t =
      (shiftWeight z q (edgeCurrent B lam) * G.sMoment H (∅ : Finset (Fin m × Fin 0)) t *
        (∏ e, (t e : ℂ)⁻¹) ^ H) • fibreMap n m H 0 ((holSlots m H).map fun p =>
          ExteriorAlgebra.ι ℂ (G.flowForm (edgeCurrent B lam) p)).prod := by
  let J := edgeCurrent B lam
  have hl : ((slotList m H 0).map fun i => ExteriorAlgebra.ι ℂ (slotScale i t • G.posE i.1 i.2 +
      (slotNum i t * Sum.elim (J i.1) Fin.elim0 i.2) • timeVec i.1 : GraphDir n m H 0 → ℂ)).prod =
      (∏ e, (t e : ℂ)⁻¹) ^ H • ((holSlots m H).map fun p =>
        ExteriorAlgebra.ι ℂ (G.flowForm J p)).prod := by
    rw [slotList_holSlots, List.map_map, List.map_congr_left (g := fun p =>
      (t p.1 : ℂ)⁻¹ • ExteriorAlgebra.ι ℂ (G.flowForm J p)) fun p _ => ?_, prod_map_smul,
      prod_holSlots, Fintype.prod_prod_type]
    · simp only [Finset.prod_const, Finset.prod_pow, Finset.card_univ, Fintype.card_fin]
    · simp only [Function.comp_apply, slotScale, slotNum, Sum.elim_inl, flowForm, ← map_smul]
      congr 1
      module
  refine (Grassmann.monomial (J := Fin m)).ext_elem fun K => ?_
  change Grassmann.coeff K _ = Grassmann.coeff K _
  have h := G.apply_prod_slots (Grassmann.coeff K ∘ₗ fibreMap n m H 0)
    (fun i => Sum.elim (J i.1) Fin.elim0 i.2) t
  rw [hl, map_smul, LinearMap.comp_apply] at h
  rw [G.coeff_omegaD_response hG K lam z q ht hB, mul_smul, map_smul, map_smul, ← h, smul_eq_mul,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Subsingleton.elim (realPart D) ∅, Finset.prod_empty, mul_one]
  simp only [J, Sum.elim_inl, currentProduct]
  ring

theorem posE_pos (G : Graph (n + 1) m) (e : Fin m) (c : Fin H ⊕ Fin T) (v : Fin n)
    (c' : Fin H ⊕ₗ Fin T) : G.posE e c (GraphDir.pos v c' : GraphDir n m H T) =
      if toLex c = c' then (G.incidence e v : ℂ) else 0 := by
  have h (w : Fin n) : (posVec w (toLex c) : GraphDir n m H T → ℂ) (GraphDir.pos v c') =
      if w = v ∧ toLex c = c' then 1 else 0 := by
    simp [posVec, GraphDir.pos, Pi.single_apply, eq_comm]
  simp only [posE, Finset.sum_apply, Pi.smul_apply, h, smul_eq_mul]
  by_cases hc : toLex c = c' <;> simp [hc]

theorem timeVec_pos (e : Fin m) (v : Fin n) (c : Fin H ⊕ₗ Fin T) :
    (timeVec e : GraphDir n m H T → ℂ) (GraphDir.pos v c) = 0 := by
  simp [timeVec, GraphDir.pos, GraphDir.time]

/-- **Kirchhoff's laws** for the currents with the sources `λ`: the law of the vertices, and the
products of the currents and the Schwinger times are the differences of a potential. -/
theorem edgeCurrent_laws {G : Graph (n + 1) m} (hG : G.Connected) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B) (lam : Fin n → Fin H → ℂ)
    (a : Fin H) : (∀ v, ∑ e, edgeCurrent B lam e a * (G.incidence e v : ℂ) = lam v a) ∧
      ∃ p : Fin n → ℂ, ∀ e, edgeCurrent B lam e a * t e = ∑ v, (G.incidence e v : ℂ) * p v := by
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective (G.kirchhoff_injective hG ht)
    (fun v => lam v a)
  have hJ (e) : edgeCurrent B lam e a = G.current t p e := by
    rw [hB p e, hp]
    rfl
  refine ⟨fun v => ?_, p, fun e => ?_⟩
  · rw [← show G.kirchhoff t p v = lam v a from congrFun hp v, kirchhoff_eq_sum_current]
    exact Finset.sum_congr rfl fun e _ => by rw [hJ, mul_comm]
  · rw [hJ, current, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ht e).ne')]

end HTProof.Graph

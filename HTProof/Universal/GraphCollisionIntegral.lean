module

public import HTProof.Universal.GraphCollisionSymbol

/-!
# The diagonal integral in U8(d)

Layer U. Express the action of the momentum polynomial as a single absolutely
convergent integral. The derivatives act on the original test coefficients,
before the pullback to the diagonal.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory MvPolynomial Filter Topology

variable {n m H T k : ℕ} {v : Fin (n + 1)} {f : (Fin (n + 1) → Space H T) → ℂ}
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

theorem Enveloped.integrable_diagonal_word
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (l : List (Fin n × Fin H)) : Integrable (fun z => wirtWord l f (fun _ => z)) volume := by
  induction l generalizing f with
  | cons i l ih => exact ih (hf.wirt i.1.castSucc i.2)
  | nil =>
    obtain ⟨C, hC⟩ := hf.exists_norm_le
    have hi : Integrable (fun z : Space H T => C * Real.exp (-Space.esq z)) volume := by
      simpa using (integrable_exp_esq (H := H) (T := T) (t := 1 / 2) (by norm_num)).const_mul C
    change Integrable (fun z => f (fun _ => z)) volume
    refine hi.mono' (hf.1.continuous.comp (continuous_pi fun _ => continuous_id)).aestronglyMeasurable
      (.of_forall fun z => ?_)
    simpa only [Graph.quad_pin, div_one] using hC (fun _ => z)

/-- Substitute holomorphic derivatives for the momenta in a scalar coefficient. -/
noncomputable def polyDeriv (P : MvPolynomial (Fin n × Fin H) ℂ)
    (f : (Fin (n + 1) → Space H T) → ℂ) (x : Fin (n + 1) → Space H T) : ℂ :=
  ∑ d ∈ P.support, P.coeff d * wirtWord (Finsupp.toMultiset d).toList f x

theorem diagonalJet_integral
    (hf : Enveloped (fun x => Real.exp (-(Graph.pin v).quad x fun _ => 1)) f)
    (P : MvPolynomial (Fin n × Fin H) ℂ) :
    Integrable (fun z => polyDeriv P f (fun _ => z)) volume ∧
      diagonalJet f P = ∫ z, polyDeriv P f (fun _ => z) := by
  have hi (d : Fin n × Fin H →₀ ℕ) (_ : d ∈ P.support) :=
    (hf.integrable_diagonal_word (Finsupp.toMultiset d).toList).const_mul (P.coeff d)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  conv_lhs => rw [P.as_sum, map_sum]
  unfold polyDeriv
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hm : monomial d (P.coeff d) = P.coeff d • monomial d (1 : ℂ) := by
    rw [← C_mul', C_mul_monomial, mul_one]
  rw [hm, map_smul, smul_eq_mul, diagonalJet_monomial, integral_const_mul]

/-- Apply the polynomial to all scalar coefficients of a form. -/
noncomputable def polyDerivForm (P : MvPolynomial (Fin n × Fin H) ℂ)
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)) :
    Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T) :=
  fun x => ∑ I, polyDeriv P (Form.coeff I a) x • Grassmann.monomial I

/-- The diagonal pullback with the one-position normalization of the volume. -/
noncomputable def diagonalIntegrand (P : MvPolynomial (Fin n × Fin H) ℂ)
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)) (z : Space H T) : ℂ :=
  (Grassmann.coeff ∅ ∘ₗ fibreMap 1 0 H T)
    (Collision.pull (polyDerivForm P a (fun _ => z)))

theorem diagonalAction_integral (ha : IsTestData a) (P : MvPolynomial (Fin n × Fin H) ℂ) :
    Integrable (diagonalIntegrand P a) volume ∧ diagonalAction a P =
      (-1 : ℂ) ^ ((H + T) * ((H + T) * n)) * ∫ z, diagonalIntegrand P a z := by
  obtain ⟨v, hv⟩ := ha.exists_enveloped
  let c := fun I : Finset (PosDir (n + 1) H T) =>
    (Grassmann.coeff ∅ ∘ₗ fibreMap 1 0 H T) (Collision.pull (Grassmann.monomial I))
  have hi (I : Finset (PosDir (n + 1) H T)) (_ : I ∈ Finset.univ) :=
    (diagonalJet_integral (hv I) P).1.mul_const (c I)
  have he : diagonalIntegrand P a = fun z =>
      ∑ I, polyDeriv P (Form.coeff I a) (fun _ => z) * c I := by
    funext z
    simp only [diagonalIntegrand, polyDerivForm, map_sum, map_smul, smul_eq_mul, c]
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum, diagonalAction, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_mul_const, LinearMap.smul_apply, smul_eq_mul, (diagonalJet_integral (hv I) P).2]
  unfold diagonalVolume c
  ring

/-- **U8(d), the whole graph.** The lower-face sum with its cutoff removed,
as the upper time tends to zero, is the signed diagonal integral of the
operator with symbol the corresponding shift derivative of `I` at zero. -/
theorem Graph.u8d_whole (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) ∧
      (∀ lam : Fin n → Fin H → ℂ, G.I T lam 0 q = eval (fun i => lam i.1 i.2) P) ∧
      Integrable (diagonalIntegrand P a) volume ∧
      Tendsto (G.lowerFlux a q) (𝓝[>] 0)
        (𝓝 ((-1 : ℂ) ^ ((H + T) * ((H + T) * n)) * ∫ z, diagonalIntegrand P a z)) := by
  obtain ⟨P, hP, he, ht⟩ := G.tendsto_lowerFlux_I hG hd ha hl q
  obtain ⟨hi, h⟩ := diagonalAction_integral ha P
  exact ⟨P, hP, he, hi, h ▸ ht⟩

section Fixed

variable {b : Form (Fin 2 → Space H T) (PosDir 2 H T)}

theorem Graph.connected_two (G : Graph 2 (m + 1)) : G.Connected := by
  intro v w
  by_cases h : v = w
  · subst w
    exact .refl
  refine .single ⟨0, ?_⟩
  have he := G.src_ne_tgt 0
  omega

theorem Graph.laman_one_edge (G : Graph 2 1) (H T : ℕ) : G.Laman H T := by
  have h : G.tau H T Finset.univ = 0 := by
    simp [Graph.tau, Graph.edgeList]
    ring
  refine ⟨h, fun S hS => ?_⟩
  have he : S = Finset.univ := Finset.eq_univ_of_card S (by
    have hs := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hs ⊢
    omega)
  rw [he, h]

/-- **U8(d) at fixed positive upper time for one edge.** There are no
remaining Schwinger times on the lower face. -/
theorem Graph.u8d_one_edge (G : Graph 2 1) (hd : 0 < H + T) (hb : IsTestData b)
    (q : Fin k → Fin 1 × Fin H) {L : ℝ} (hL : 0 < L) :
    ∃ P : MvPolynomial (Fin 1 × Fin H) ℂ, P.IsHomogeneous k ∧
      (∀ lam : Fin 1 → Fin H → ℂ, G.I T lam 0 q = eval (fun i => lam i.1 i.2) P) ∧
      Integrable (diagonalIntegrand P b) volume ∧
      Tendsto (fun ε : ℝ => ∑ e, G.boxFaceD b q ε L e ε) (𝓝[>] 0)
        (𝓝 ((-1 : ℂ) ^ ((H + T) * (H + T)) * ∫ z, diagonalIntegrand P b z)) := by
  obtain ⟨P, hP, he, hi, ht⟩ := G.u8d_whole G.connected_two hd hb (G.laman_one_edge H T) q
  simp only [Nat.zero_add, mul_one, Nat.add_sub_cancel] at hP ht
  refine ⟨P, hP, he, hi, ?_⟩
  have hc : G.lowerFlux b q = fun _ => G.lowerFlux b q L := by
    funext R
    have h : (fun _ : Fin 0 => R) = fun _ => L := Subsingleton.elim _ _
    simp only [Graph.lowerFlux, Graph.boxFaceD, timeBox, h]
  have heq := tendsto_nhds_unique (hc ▸ ht :
    Tendsto (fun _ : ℝ => G.lowerFlux b q L) (𝓝[>] 0) _) tendsto_const_nhds
  rw [heq, G.lowerFlux_eq G.connected_two hd hb q hL]
  exact G.tendsto_lowerFaces G.connected_two hd hb q hL

/-- In two or more directions, a second edge between two vertices already
violates the Laman inequality. Every lower face vanishes at positive cutoff. -/
theorem Graph.lowerFace_two_parallel (G : Graph 2 (m + 2)) (hd : 1 < H + T)
    (b : Form (Fin 2 → Space H T) (PosDir 2 H T)) (q : Fin k → Fin (m + 2) × Fin H)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ) (e : Fin (m + 2)) : G.boxFaceD b q ε L e ε = 0 := by
  have hτ : G.tau H T Finset.univ < 0 := by
    have h : (0 : ℤ) < ((H + T : ℕ) : ℤ) - 1 := by omega
    have he : (G.edgeList Finset.univ).length = m + 2 := by simp [Graph.edgeList]
    rw [Graph.tau, he, Finset.card_univ, Fintype.card_fin]
    push_cast at h ⊢
    linarith [mul_nonneg h.le (Int.natCast_nonneg m)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  rw [G.wD_eq_zero (by omega) _ (by simp) hτ b q
    (insertNth_pos e hε fun j => hε.trans_le (hu.1 j)), mul_zero, map_zero]

end Fixed

end HTProof

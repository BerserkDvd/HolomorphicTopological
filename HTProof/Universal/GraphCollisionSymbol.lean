module

public import HTProof.Universal.GraphCollisionDensity
public import HTProof.Universal.GraphDiagonalJet
public import HTProof.Universal.GraphCollisionBerezin

/-!
# The symbol of the whole-graph collision

Layer U, statement U8(d). Compare each scalar jet with the anchored plane-wave
calculation by using the same Kirchhoff response in the two expansions.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory MvPolynomial Filter Topology

variable {n m H T k : ℕ}

theorem prod_slotWord {M : Type*} [CommMonoid M] (D : Finset (Slot m H T))
    (q : Fin k → Fin m × Fin H) (f : Fin m × Fin H → M) :
    ∏ i, f (slotWord D q i) = (∏ j ∈ holPart D, f j) * ∏ i, f (q i) := by
  have h : ∏ i, f (slotWord D q i) = ∏ j ∈ yLabels D k, f (Sum.elim id q j) := by
    rw [← Finset.prod_coe_sort (yLabels D k) fun j => f (Sum.elim id q j)]
    exact Fintype.prod_equiv (yLabels D k).equivFin.symm _ _ fun i => rfl
  rw [h, yLabels, Finset.prod_disjSum]
  rfl

variable (G : Graph (n + 1) m) {t : Fin m → ℝ} {B : Fin m → Fin n → ℂ}

/-- The momentum polynomial for a time coefficient, in terms of the currents. -/
noncomputable def Graph.slotPoly (T : ℕ) (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H)
    (t : Fin m → ℝ) (B : Fin m → Fin n → ℂ) : MvPolynomial (Fin n × Fin H) ℂ :=
  ∑ D : Finset (Slot m H T), C ((-1) ^ k *
    (G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D * slotWeight D t) *
      G.sMoment H (realPart D) t) * edgePoly B (slotWord D q)

theorem Graph.eval_slotPoly (hG : G.Connected) (T : ℕ) (K : Finset (Fin m))
    (q : Fin k → Fin m × Fin H) (ht : ∀ i, 0 < t i) (hB : G.IsResponse t B)
    (lam : Fin n → Fin H → ℂ) :
    eval (fun i => lam i.1 i.2) (G.slotPoly T K q t B) =
      Grassmann.coeff K (G.omegaD T lam 0 q t) := by
  obtain ⟨x, hx, hk⟩ := G.exists_kirchhoff (T := T) hG lam ht
  let y (j : Fin m × Fin H) := yCoord j.2 (G.anchoredEdgeMap j.1 (x, t))
  have hy (j : Fin m × Fin H) : ∑ v, B j.1 v * lam v j.2 = y j := by
    simp only [y, hB.yCoord_eq, hk]
  have hz : G.zFactor q (x, t) = (-1) ^ k * ∏ i, y (q i) := by
    simp only [Graph.zFactor, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, y]
  have h0 : G.zDot 0 (x, t) = 0 := by simp [Graph.zDot]
  rw [G.coeff_omegaD_localized hG K lam 0 q ht x hx hk, h0, neg_zero, Complex.exp_zero,
    one_mul, hz, Finset.mul_sum, Graph.slotPoly, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp only [map_mul, eval_C, edgePoly, map_prod, map_sum, eval_X, hy, prod_slotWord]
  unfold Graph.sMoment slotWeight y
  ring

theorem Graph.slotPoly_homogeneous (hG : G.Connected) (T : ℕ) (K : Finset (Fin m))
    (q : Fin k → Fin m × Fin H) (ht : ∀ i, 0 < t i) (hB : G.IsResponse t B) :
    (G.slotPoly T K q t B).IsHomogeneous (k + H * m - H * n) := by
  obtain ⟨P, hP, he⟩ := G.coeff_omegaD_polynomial hG T K q ht
  have heq : G.slotPoly T K q t B = P := by
    apply MvPolynomial.funext
    intro x
    exact (G.eval_slotPoly hG T K q ht hB (fun v a => x (v, a))).trans (he _)
  rwa [heq]

/-- Integrate the diagonal pullback of the test after applying a polynomial
in the holomorphic derivatives. The volume includes the orientation sign for
the test on the left of the graph form. -/
noncomputable def diagonalAction (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)) :
    Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ) :=
  ∑ I, diagonalVolume I • diagonalJet (Form.coeff I a)

variable (Γ : Graph (n + 1) (m + 1))
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}

theorem Graph.collisionCoeff_eq_action (ha : IsTestData a) (hl : Γ.Laman H T)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1)) (t : Fin (m + 1) → ℝ)
    (B : Fin (m + 1) → Fin n → ℂ) :
    Γ.collisionCoeff a q e t B =
      diagonalAction a (Γ.slotPoly T (Finset.univ.erase e) q t B) := by
  obtain ⟨v, hv⟩ := ha.exists_enveloped
  rw [Graph.collisionCoeff, diagonalAction, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, Graph.slotPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Γ.lift_slotConst_diag hl e I D, C_mul', map_smul, smul_eq_mul,
    diagonalJet_edgePoly (hv I)]
  ring

/-- **Whole-graph term of U8(d).** For a connected Laman graph the iterated
lower-face limit is the diagonal action of the coefficient of `I` in the
shifts. The lower cutoff is removed first. This does not identify the terms
of proper subgraphs at fixed positive upper time. -/
theorem Graph.tendsto_lowerFlux_I (hG : Γ.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : Γ.Laman H T) (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) ∧
      (∀ lam : Fin n → Fin H → ℂ, Γ.I T lam 0 q = eval (fun i => lam i.1 i.2) P) ∧
      Tendsto (Γ.lowerFlux a q) (𝓝[>] 0) (𝓝 (diagonalAction a P)) := by
  refine Γ.tendsto_lowerFlux_of_jet hG hd ha hl q (diagonalAction a) fun s c hc e u hu => ?_
  have ht := faceTimes_pos e hu
  obtain ⟨B, hB⟩ := Γ.exists_response hG ht
  have h := Γ.tendsto_coeff_wD_laman hG ha hl q e ht hB
  rw [Γ.collisionCoeff_eq_action ha hl, hc _ (Γ.slotPoly_homogeneous hG T _ q ht hB)] at h
  have he (x : Fin n × Fin H → ℂ) :
      eval x (Γ.slotPoly T (Finset.univ.erase e) q (faceTimes e u) B) =
        Grassmann.coeff (Finset.univ.erase e)
          (Γ.omegaD T (fun v i => x (v, i)) 0 q (faceTimes e u)) :=
    Γ.eval_slotPoly hG T _ q ht hB (fun v i => x (v, i))
  simp only [he] at h
  have h' := h.sub_const (∑ x ∈ s, c x * Grassmann.coeff (Finset.univ.erase e)
    (Γ.omegaD T (fun v i => x (v, i)) 0 q (faceTimes e u)))
  rw [sub_self] at h'
  refine h'.congr' (eventually_nhdsWithin_of_forall fun L hL => ?_)
  have hp : ∀ i, 0 < (L • faceTimes e u) i := fun i => mul_pos hL (ht i)
  dsimp only
  rw [smul_sub, ← Γ.coeff_wD_diag hl e a q hp, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Γ.omegaD_dilate T hG _ _ q ht (show 0 < L from hL),
    Grassmann.coeff_dilate, Finset.card_erase_of_mem (Finset.mem_univ e),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← mul_smul_comm,
    Complex.real_smul, Complex.ofReal_pow]

end HTProof

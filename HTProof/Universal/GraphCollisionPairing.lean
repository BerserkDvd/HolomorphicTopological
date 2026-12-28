module

public import HTProof.Universal.GraphCollisionDegrees

/-!
# Integrating the inner symbol against a quotient functional

Layer U, statement U8(d). A linear functional on the inner momentum
polynomials commutes with the sum of projective face integrals. It may
include a substitution into a polynomial algebra, exterior derivatives,
and test moments. Only finite interpolation at the fixed degree is needed.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology MvPolynomial

variable {n m H T k : ℕ} (G : Graph (n + 1) (m + 1))

/-- The inner face polynomial paired with a scalar functional. -/
noncomputable def pairedFace (T : ℕ) (q : Fin k → Fin (m + 1) × Fin H)
    (φ : Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ))
    (e : Fin (m + 1)) (u : Fin m → ℝ) : ℂ :=
  (-1 : ℂ) ^ e.val * φ (G.slotPoly T (Finset.univ.erase e) q (faceTimes e u)
    (Classical.epsilon (G.IsResponse (faceTimes e u))))

theorem integral_pairedFace (hg : G.Connected) (hl : G.Laman H T)
    (q : Fin k → Fin (m + 1) × Fin H) (φ : Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ)) :
    (∀ e, IntegrableOn (G.pairedFace T q φ e) (timeCube m)) ∧
      (∑ e, ∫ u in timeCube m, G.pairedFace T q φ e u) = φ (G.momentumPoly T q) := by
  obtain ⟨P,hP,he⟩ := G.I_polynomial hg hl q
  obtain ⟨s,c,hc⟩ := exists_eval_sum_homogeneous (k + H * (m + 1) - H * n) φ
  let F := fun (x : Fin n × Fin H → ℂ) => G.faceDensity T (fun v i => x (v,i)) 0 q
  have hi (x e) : IntegrableOn (F x e) (timeCube m) := G.u6 hg hl _ _ _ _
  have heq (e) : G.pairedFace T q φ e =ᵐ[volume.restrict (timeCube m)]
      fun u => ∑ x ∈ s, c x * F x e u := by
    filter_upwards [ae_restrict_mem measurableSet_timeCube] with u hu
    have ht := faceTimes_pos e hu
    have hB := Classical.epsilon_spec (G.exists_response hg ht)
    rw [pairedFace, hc _ (G.slotPoly_homogeneous hg T _ q ht hB), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := G.eval_slotPoly hg T (Finset.univ.erase e) q ht hB (fun v i => x (v,i))
    change eval x _ = _ at hx
    rw [hx, mul_left_comm, show F x e u = _ from G.faceDensity_eq T _ _ _ e u]
  constructor
  · intro e
    exact (integrable_finsetSum s fun x _ => (hi x e).const_mul (c x)).congr (heq e).symm
  · have hs (e) : (∫ u in timeCube m, G.pairedFace T q φ e u) =
        ∑ x ∈ s, c x * ∫ u in timeCube m, F x e u := by
      rw [integral_congr_ae (heq e), integral_finsetSum _ (fun x _ => (hi x e).const_mul (c x))]
      simp only [integral_const_mul]
    rw [G.momentumPoly_eq T q he, hc _ hP]
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (fun z => c x * z) (he (fun v i => x (v,i)))

variable {ι : Type}

noncomputable def substitutedPairing (u : Fin (n + 1) × Fin H → MvPolynomial ι ℂ)
    (φ : Module.Dual ℂ (MvPolynomial ι ℂ)) : Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ) :=
  φ.comp (aeval fun i : Fin n × Fin H => u (i.1.castSucc,i.2)).toLinearMap

/-- Substitution and application of any fixed exterior functional may
both be performed before integrating the marked inner coefficient. -/
theorem integral_substituteI (hg : G.Connected) (hl : G.Laman H T)
    (q : List (Fin (m + 1) × Fin H)) (u : Fin (n + 1) × Fin H → MvPolynomial ι ℂ)
    (φ : Module.Dual ℂ (MvPolynomial ι ℂ)) :
    (∀ e, IntegrableOn (G.pairedFace T q.get (substitutedPairing u φ) e) (timeCube m)) ∧
    (∑ e, ∫ p in timeCube m, G.pairedFace T q.get (substitutedPairing u φ) e p) =
      φ (G.substituteI T q u) :=
  G.integral_pairedFace hg hl q.get (substitutedPairing u φ)

end HTProof.Graph

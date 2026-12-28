module

public import HTProof.Universal.GraphPlaneSlices
public import HTProof.Universal.GraphSeries

/-!
# From effective momenta to a differential operator

Layer U, statement U7. A shift derivative multiplies the localized
coefficient by minus the edge current. Evaluate the polynomial weight
of the inner graph at the momentum plus the signed shift derivatives,
then apply the resulting polynomial to the quotient form.
-/

@[expose] public section

namespace HTProof.Graph

open MeasureTheory MvPolynomial Grassmann Function

variable {n m s r a b H T k : ℕ}

theorem coeff_omegaP_response (G : Graph (n + 1) m) (hg : G.Connected)
    (T : ℕ) (K : Finset (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) {B : Fin m → Fin n → ℂ} (hB : G.IsResponse t B)
    (R : MvPolynomial (Fin m × Fin H) ℂ) (q : Fin k → Fin m × Fin H) :
    coeff K (G.omegaP T lam z (R * ∏ j, X (q j)) t) =
      eval (fun j => -edgeCurrent B lam j.1 j.2) R * coeff K (G.omegaD T lam z q t) := by
  induction R using MvPolynomial.induction_on generalizing k with
  | C c => rw [coeff_omegaP_C_mul, omegaP_prod_X, eval_C]
  | add R R' hR hR' =>
    rw [add_mul, G.coeff_omegaP_add T hg lam z _ _ ht, hR, hR', map_add, add_mul]
  | mul_X R i hR =>
    let p : Fin (k + 1) → Fin m × Fin H := Fin.cons i q
    have hprod : R * X i * ∏ j, X (q j) = R * ∏ j, X (p j) := by
      rw [Fin.prod_univ_succ, mul_assoc]
      simp [p]
    rw [hprod, hR, G.coeff_omegaD_response hg K lam z p ht hB,
      G.coeff_omegaD_response hg K lam z q ht hB, map_mul, eval_X]
    unfold shiftWeight
    rw [Fin.prod_univ_succ]
    simp only [p, Fin.cons_zero, Fin.cons_succ]
    ring

namespace Split

variable {G : Graph (n + 1) (m + 1)} (S : G.Split s r (a + 1) b)

/-- The inner weight at λ + ∂, as a polynomial in the exterior shift derivatives. -/
noncomputable def pairOperator (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (l : List (Fin (a + 1) × Fin H)) : MvPolynomial (Fin b × Fin H) ℂ :=
  aeval (fun p : Fin s × Fin H =>
    C (lam (S.vin p.1) p.2) + ∑ j, C (G.incidence (S.eout j) (S.vin p.1) : ℂ) * X (j,p.2))
    (S.inner.momentumPoly T l.get)

theorem eval_pairOperator (hin : S.inner.Connected) (hl : S.inner.Laman H T)
    (lam : Fin n → Fin H → ℂ) (l : List (Fin (a + 1) × Fin H)) (D : Fin b → Fin r → ℂ) :
    eval (fun j => -edgeCurrent D (lam ∘ S.vout) j.1 j.2) (S.pairOperator T lam l) =
      S.inner.I T (S.effectiveMomentum D lam) 0 l.get := by
  obtain ⟨P,_,hp⟩ := S.inner.I_polynomial hin hl l.get
  rw [pairOperator, S.inner.momentumPoly_eq T _ hp, hp]
  let f := fun p : Fin s × Fin H =>
    C (lam (S.vin p.1) p.2) + ∑ j, C (G.incidence (S.eout j) (S.vin p.1) : ℂ) *
      (X (j,p.2) : MvPolynomial (Fin b × Fin H) ℂ)
  let y := fun j : Fin b × Fin H => -edgeCurrent D (lam ∘ S.vout) j.1 j.2
  let φ : MvPolynomial (Fin s × Fin H) ℂ →ₐ[ℂ] ℂ := (aeval y).comp (aeval f)
  have h := DFunLike.congr_fun (aeval_unique φ) P
  simpa only [φ, f, y, Function.comp_def, AlgHom.comp_apply, aeval_X, aeval_eq_eval, map_add, map_sum, map_mul,
    eval_C, eval_X, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, effectiveMomentum] using h

noncomputable def pairPolynomial (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (l : List (Fin (a + 1) × Fin H)) (w : List (Fin b × Fin H)) :=
  S.pairOperator T lam l * ∏ j, X (w.get j)

theorem pairOperator_density (hin : S.inner.Connected) (hl : S.inner.Laman H T)
    (hout : S.outer.Connected) (lam : Fin n → Fin H → ℂ)
    (l : List (Fin (a + 1) × Fin H)) (w : List (Fin b × Fin H))
    (i : Fin b) {t : Fin b → ℝ} (ht : t ∈ timeCube b) :
    S.inner.I T (S.momentumAt lam i t) 0 l.get * S.outerDensity T lam 0 w i t =
      coeff Finset.univ (θ i * S.outer.omegaP T (lam ∘ S.vout) 0
        (S.pairPolynomial T lam l w) (update t i 1)) := by
  have hp (j) : 0 < update t i 1 j := by
    obtain rfl | h := eq_or_ne j i
    · simp
    rw [update_of_ne h]
    exact (ht _ (Set.mem_univ _)).1
  rw [outerDensity, coeff_univ_θ_mul i (S.outer.omegaP _ _ _ _ _),
    coeff_univ_θ_mul i (S.outer.omegaD _ _ _ _ _), pairPolynomial,
    S.outer.coeff_omegaP_response hout T _ _ _ hp (S.outer.responseAt_spec hout hp),
    S.eval_pairOperator hin hl, mul_left_comm]
  rfl

end Split

end HTProof.Graph

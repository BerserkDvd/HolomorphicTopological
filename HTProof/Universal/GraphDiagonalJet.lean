module

public import HTProof.Universal.GraphScalarCollision
public import HTProof.Analysis.SecondDeriv
public import HTProof.Analysis.PolynomialIntegral

/-!
# The action of momentum polynomials on the test

Layer U, statement U8(d). Substitute the holomorphic derivatives in the
non-root positions, restrict to the diagonal and integrate. Mixed derivatives
commute, so the result depends only on the commutative polynomial.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory MvPolynomial

variable {n m H T k : ℕ} {g : (Fin (n + 1) → Space H T) → ℝ}
  {f : (Fin (n + 1) → Space H T) → ℂ}

noncomputable def wirtFrame (n H T : ℕ) :
    Frame (Fin n → Space H T) (Fin n × Fin H) where
  re j := (2 : ℝ)⁻¹ • Pi.single j.1 (Pi.single j.2 1, 0)
  im j := (2 : ℝ)⁻¹ • Pi.single j.1 (Pi.single j.2 (-I), 0)

theorem wirt_eq (v : Fin n) (a : Fin H) :
    wirt (T := T) v a = (wirtFrame n H T).deriv (v, a) := by
  funext h x
  simp only [wirt, Frame.deriv, wirtFrame, map_smul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

theorem Enveloped.wirt_comm (hf : Enveloped g f) (i j : Fin n × Fin H) :
    HTProof.wirt i.1.castSucc i.2 (HTProof.wirt j.1.castSucc j.2 f) =
      HTProof.wirt j.1.castSucc j.2 (HTProof.wirt i.1.castSucc i.2 f) := by
  funext x
  simp only [wirt_eq]
  exact Frame.deriv_deriv_comm _ _ _ _ ((hf.1.of_le (by simp)).contDiffAt)

noncomputable def wirtWord (l : List (Fin n × Fin H))
    (f : (Fin (n + 1) → Space H T) → ℂ) :=
  l.foldl (fun h i => wirt i.1.castSucc i.2 h) f

theorem Enveloped.wirtWord_perm (hf : Enveloped g f) {l l' : List (Fin n × Fin H)}
    (h : l.Perm l') : wirtWord l f = wirtWord l' f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (hf.wirt i.1.castSucc i.2)
  | swap i j l =>
    simp only [wirtWord, List.foldl_cons, hf.wirt_comm i j]
  | trans _ _ ih ih' => exact (ih hf).trans (ih' hf)

/-- Apply a momentum polynomial in the non-root holomorphic derivatives,
then restrict to the diagonal and integrate in the common position. -/
noncomputable def diagonalJet (f : (Fin (n + 1) → Space H T) → ℂ) :
    Module.Dual ℂ (MvPolynomial (Fin n × Fin H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, wirtWord (Finsupp.toMultiset d).toList f (fun _ => z)

theorem diagonalJet_monomial (f : (Fin (n + 1) → Space H T) → ℂ)
    (d : Fin n × Fin H →₀ ℕ) :
    diagonalJet f (monomial d 1) =
      ∫ z, wirtWord (Finsupp.toMultiset d).toList f (fun _ => z) := by
  unfold diagonalJet
  exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

theorem diagonalJet_X_mul (hf : Enveloped g f) (i : Fin n × Fin H)
    (P : MvPolynomial (Fin n × Fin H) ℂ) :
    diagonalJet f (X i * P) = diagonalJet (wirt i.1.castSucc i.2 f) P := by
  suffices h : diagonalJet f ∘ₗ LinearMap.mulLeft ℂ (X i) =
      diagonalJet (wirt i.1.castSucc i.2 f) from DFunLike.congr_fun h P
  refine (basisMonomials _ ℂ).ext fun d => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_basisMonomials, X]
  rw [monomial_mul_monomial, mul_one, diagonalJet_monomial, diagonalJet_monomial]
  have hp : (Finsupp.toMultiset (Finsupp.single i 1 + d)).toList.Perm
      (i :: (Finsupp.toMultiset d).toList) := by
    rw [← Multiset.coe_eq_coe]
    change _ = i ::ₘ (↑(Finsupp.toMultiset d).toList : Multiset _)
    rw [Multiset.coe_toList, Multiset.coe_toList, map_add,
      Finsupp.toMultiset_single, one_smul, Multiset.singleton_add]
  rw [hf.wirtWord_perm hp]
  rfl

/-- The product of the linear edge currents as a polynomial in net currents. -/
noncomputable def edgePoly (B : Fin m → Fin n → ℂ) (q : Fin k → Fin m × Fin H) :
    MvPolynomial (Fin n × Fin H) ℂ :=
  ∏ i, ∑ v, C (B (q i).1 v) * X (v, (q i).2)

theorem diagonalJet_edgePoly (hf : Enveloped g f) (B : Fin m → Fin n → ℂ)
    (q : Fin k → Fin m × Fin H) :
    diagonalJet f (edgePoly B q) = edgeJet B k q f := by
  induction k generalizing f with
  | zero =>
    have h : edgePoly B q = monomial 0 1 := by simp [edgePoly, monomial_zero']
    rw [h, diagonalJet_monomial, edgeJet]
    simp [wirtWord]
  | succ k ih =>
    rw [edgePoly, Fin.prod_univ_succ, Finset.sum_mul, map_sum, edgeJet]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc, C_mul', map_smul, smul_eq_mul, diagonalJet_X_mul hf,
      ← ih (hf.wirt v.castSucc (q 0).2) (Fin.tail q)]
    rfl

end HTProof

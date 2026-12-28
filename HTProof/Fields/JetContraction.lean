module

public import HTProof.Fields.Pairing

/-!
# Contraction of jets

Layer F, statement F2. The contraction of a polynomial in the derivatives
of the input letters is a polynomial in the derivatives of the surviving
letters. This follows from U6. Equality of the latter polynomials is
tested at all assignments of momenta to the surviving letters.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial

variable {n m H T k : ℕ} {ι : Type} [Fintype ι]
variable (G : Graph (n + 1) (m + 1)) (r : ι → Fin (n + 1))
  (hg : G.Connected) (hl : G.Laman H T)

theorem word_polynomial (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ Q : Jets ι H, ∀ x : ι × Fin H → ℂ,
      G.Iz hg hl (fun v => remainder r x v.castSucc) 0 (∏ i, X (q i)) = eval x Q := by
  obtain ⟨P,_,hP⟩ := G.I_polynomial hg hl q
  let f : Fin n × Fin H → Jets ι H := fun p =>
    ∑ i, if r i = p.1.castSucc then X (i,p.2) else 0
  refine ⟨aeval f P, fun x => ?_⟩
  rw [G.Iz_prod_X, hP]
  let φ : Jets (Fin n) H →ₐ[ℂ] ℂ := (aeval x).comp (aeval f)
  have he (p : Fin n × Fin H) : φ (X p) = remainder r x p.1.castSucc p.2 := by
    simp only [φ, AlgHom.comp_apply, aeval_X, f, map_sum, apply_ite, map_zero, remainder]
  have h := DFunLike.congr_fun (aeval_unique φ) P
  simp only [Function.comp_def, he, aeval_eq_eval] at h
  exact h.symm

theorem amplitude_polynomial_aux (P : Jets (Letter (m + 1) ι) H)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ Q : Jets ι H, ∀ x : ι × Fin H → ℂ,
      G.Iz hg hl (fun v => remainder r x v.castSucc) 0
        (substitute _ x P * ∏ i, X (q i)) = eval x Q := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C c =>
    obtain ⟨Q,hQ⟩ := word_polynomial G r hg hl q
    refine ⟨C c * Q, fun x => ?_⟩
    rw [substitute, aeval_C, algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, map_smul,
      smul_eq_mul, hQ, map_mul, eval_C]
  | add P P' h h' =>
    obtain ⟨Q,hQ⟩ := h q
    obtain ⟨Q',hQ'⟩ := h' q
    exact ⟨Q + Q', fun x => by rw [map_add, add_mul, map_add, hQ, hQ', map_add]⟩
  | mul_X P i h =>
    rcases i with ⟨e | e | i, a⟩
    · obtain ⟨Q,hQ⟩ := h (k := k + 1) (Fin.cons (e,a) q)
      refine ⟨Q, fun x => ?_⟩
      rw [map_mul (substitute _ x), mul_assoc, ← hQ, Fin.prod_univ_succ]
      simp [substitute]
    · obtain ⟨Q,hQ⟩ := h (k := k + 1) (Fin.cons (e,a) q)
      refine ⟨-Q, fun x => ?_⟩
      rw [map_mul (substitute _ x), mul_assoc, map_neg, ← hQ, Fin.prod_univ_succ]
      simp [substitute]
    · obtain ⟨Q,hQ⟩ := h q
      refine ⟨X (i,a) * Q, fun x => ?_⟩
      rw [map_mul (substitute _ x), mul_comm (substitute _ x P), mul_assoc, map_mul (eval x), eval_X, ← hQ]
      simp only [substitute, aeval_X, Sum.elim_inr, ← MvPolynomial.smul_eq_C_mul,
        map_smul, smul_eq_mul]

theorem amplitude_polynomial (P : Jets (Letter (m + 1) ι) H) :
    ∃ Q : Jets ι H, ∀ x, amplitude G r hg hl x P = eval x Q := by
  have h := amplitude_polynomial_aux G r hg hl P (k := 0) Fin.elim0
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, amplitude, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply] using h

/-- Polynomial contraction with the pairing of the field indices suppressed. -/
noncomputable def contract : Jets (Letter (m + 1) ι) H →ₗ[ℂ] Jets ι H where
  toFun P := Classical.choose (amplitude_polynomial G r hg hl P)
  map_add' P Q := by
    apply MvPolynomial.funext
    intro x
    rw [map_add, ← Classical.choose_spec (amplitude_polynomial G r hg hl (P + Q)) x,
      ← Classical.choose_spec (amplitude_polynomial G r hg hl P) x,
      ← Classical.choose_spec (amplitude_polynomial G r hg hl Q) x, map_add]
  map_smul' c P := by
    apply MvPolynomial.funext
    intro x
    rw [RingHom.id_apply, ← Classical.choose_spec (amplitude_polynomial G r hg hl (c • P)) x,
      map_smul, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
      ← Classical.choose_spec (amplitude_polynomial G r hg hl P) x]

theorem eval_contract (P : Jets (Letter (m + 1) ι) H) (x : ι × Fin H → ℂ) :
    eval x (contract G r hg hl P) = amplitude G r hg hl x P :=
  (Classical.choose_spec (amplitude_polynomial G r hg hl P) x).symm

/-- F2 for the jets of a fixed pairing. The choice of the root gives
an explicit primitive for the total derivative. -/
theorem contract_total (P : Jets (Letter (m + 1) ι) H) (v : Fin (n + 1)) (a : Fin H) :
    contract G r hg hl (inputTotal G r v a * P) =
      (if v = Fin.last n then total a else 0) * contract G r hg hl P := by
  apply MvPolynomial.funext
  intro x
  rw [eval_contract, amplitude_total, map_mul, eval_contract, apply_ite (eval x), map_zero]

end HTProof.Pairing

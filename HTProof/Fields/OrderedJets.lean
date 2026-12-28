module

public import HTProof.Fields.Derivatives
public import HTProof.Fields.Pairing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Ordered products of letters

Layer F, statement F2. A jet polynomial specifies the holomorphic
derivatives of an ordered list of fields. Evaluate it in any algebra
with even derivatives satisfying the Leibniz rule. No factors are
commuted, so the proof works unchanged with odd fields.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial Function

variable {k H : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

variable (d : Derivatives H A)

/-- The letters and all their derivatives, in the given order. -/
structure Letters (k : ℕ) where
  jet : Fin k → (Fin H → ℕ) → A
  step : ∀ i p a, d.D a (jet i p) = jet i (p + Pi.single a 1)

def orderedProduct : {l : ℕ} → (Fin l → A) → A
  | 0, _ => 1
  | _ + 1, f => f 0 * orderedProduct (fun i => f i.succ)

/-- A homomorphism of algebras commutes with ordered products. -/
theorem map_orderedProduct {B : Type} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (f : Fin k → A) :
    φ (orderedProduct f) = orderedProduct fun i => φ (f i) := by
  induction k with
  | zero => exact map_one φ
  | succ k ih => rw [orderedProduct, map_mul, ih, orderedProduct]

theorem derivative_product (f : Fin k → A) (a : Fin H) :
    d.D a (orderedProduct f) =
      ∑ i, orderedProduct (update f i (d.D a (f i))) := by
  induction k with
  | zero =>
    have h := d.leibniz a 1 1
    simp only [one_mul, mul_one] at h
    simpa [orderedProduct] using (add_left_cancel (show d.D a 1 + d.D a 1 = d.D a 1 + 0
      by rw [← h, add_zero]))
  | succ k ih =>
    rw [orderedProduct, d.leibniz, ih, Fin.sum_univ_succ, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
    intro i _
    rw [orderedProduct, update_of_ne (Fin.succ_ne_zero i).symm]
    congr 2
    funext j
    simp [update_apply]

namespace Letters

variable {d} (L : Letters d k)

noncomputable def word (p : Fin k × Fin H →₀ ℕ) : A :=
  orderedProduct (fun i => L.jet i (fun a => p (i,a)))

theorem derivative_word (p : Fin k × Fin H →₀ ℕ) (a : Fin H) :
    d.D a (L.word p) = ∑ i, L.word (Finsupp.single (i,a) 1 + p) := by
  unfold word
  rw [derivative_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg orderedProduct
  funext j
  by_cases h : j = i
  · subst j
    rw [update_self, L.step]
    apply congrArg (L.jet i)
    funext b
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm, add_comm]
  · rw [update_of_ne h]
    simp [Ne.symm h]

noncomputable def realize : Jets (Fin k) H →ₗ[ℂ] A :=
  (basisMonomials _ ℂ).constr ℂ L.word

theorem realize_monomial (p : Fin k × Fin H →₀ ℕ) (c : ℂ) :
    L.realize (monomial p c) = c • L.word p := by
  have h := (basisMonomials (Fin k × Fin H) ℂ).constr_basis ℂ L.word p
  rw [coe_basisMonomials] at h
  rw [show monomial p c = c • (monomial p (1 : ℂ)) by rw [← map_smul, smul_eq_mul, mul_one],
    map_smul, realize, h]

theorem realize_total (P : Jets (Fin k) H) (a : Fin H) :
    L.realize (total a * P) = d.D a (L.realize P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [mul_add, map_add, h, h', map_add, map_add]
  | monomial p c =>
    rw [total, Finset.sum_mul, map_sum, L.realize_monomial, map_smul, L.derivative_word,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [X, monomial_mul_monomial, one_mul, L.realize_monomial]

end Letters

end HTProof.Pairing

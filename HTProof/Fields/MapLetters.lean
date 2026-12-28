module

public import HTProof.Fields.ClassicalBracket
public import HTProof.Fields.LetterSubstitution

/-!
# Replacing the letters of local operators

Layer F. A map `f` of the labels which preserves the parity replaces the letters `φ^i` by `φ^(f i)`
(`mapLetters`). It commutes with the derivatives. If `f` is injective, an operator is a total
derivative, up to a constant, if and only if its image is (`mapLetters_class`). Any homomorphism
which maps the letters of one word to those of another one also maps the operators which are given
by a polynomial in the derivatives of these letters to each other (`Letters.map_realize`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator
open scoped Classical

/-- A homomorphism which maps the letters of one word to those of another one maps the realizations
of polynomials to each other. -/
theorem Letters.map_realize {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {H k : ℕ}
    {d : Derivatives H A} {d' : Derivatives H B} (L : Letters d k) (L' : Letters d' k)
    (u : A →ₐ[ℂ] B) (h : ∀ i p, u (L.jet i p) = L'.jet i p) (P : Jets (Fin k) H) :
    u (L.realize P) = L'.realize P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | monomial p z =>
    rw [L.realize_monomial, L'.realize_monomial, map_smul, Letters.word, map_orderedProduct]
    simp only [h]
    rfl

end HTProof.Pairing
end

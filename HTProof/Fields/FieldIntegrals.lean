module

public import HTProof.Fields.EdgeJets
public import HTProof.Fields.IteratedBracket
public import HTProof.Fields.JetWord
public import HTProof.Fields.TestField
public import HTProof.Universal.IntegralSum

/-!
# Test integrals with arbitrary edge and field jets

Layer F, for D2 and D3. Each monomial has a word of shift
derivatives and a word acting on the surviving letters. The
amplitude is linear in the joint polynomial. The single vertex
is evaluated separately, using the same test field.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial TensorProduct Operator JetWord
open scoped Classical

variable {ι J σ R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {H T k n m : ℕ}

/-- The values of functionals on test fields: the Grassmann parameters of the test field times the
coefficients. -/
abbrev Response (σ R : Type) [Ring R] [Algebra ℂ R] := Grassmann σ ⊗[ℂ] R
abbrev Expansion (H T : ℕ) (σ R : Type) [Ring R] [Algebra ℂ R] :=
  IntegralSum H T (Response σ R)

abbrev Powers (m k H : ℕ) := (Fin m ⊕ Fin k) × Fin H →₀ ℕ

def shiftWord (p : Powers m k H) : List (Fin m × Fin H) :=
  (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm
    (fun ia : Fin m × Fin H => p (.inl ia.1,ia.2)))).toList

def freeWord (p : Powers m k H) : List (Fin k × Fin H) :=
  (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm
    (fun ia : Fin k × Fin H => p (.inr ia.1,ia.2)))).toList

namespace TestField

variable (φ : TestField odd H T σ J) (a : Fin k → ι) (hk : 0 < k)
  (w : Fin k → Fin (n+1)) (G : Graph (n+1) m) (hg : G.Connected) (r : R)

def vertexWord (x : JetWord ι H) (l : List (Fin x.len × Fin H)) :
    Expansion H T σ R :=
  ∑ j : Fin x.len → J, Finsupp.single
    (.vertex _ (φ.remainder_test x.label j x.pos (fun _ => 0) l))
    (φ.coefficient x.label j ⊗ₜ[ℂ] r)

def vertexTerm (x : JetWord ι H) : Expansion H T σ R :=
  let P := tensorJets x.jet
  ∑ p ∈ P.support, P.coeff p • φ.vertexWord r x (Finsupp.toMultiset p).toList

def edgeWord (w : Fin k → Fin (n+1)) (r : R) {m : ℕ} (G : Graph (n+1) m) (hg : G.Connected)
    (hk : 0 < k) (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    Expansion H T σ R := by
  cases m with
  | zero => exact 0
  | succ m =>
    exact ∑ j : Fin k → J, Finsupp.single
      (.edges G hg _ (φ.remainder_test a j hk w l) q.get)
      (φ.coefficient a j ⊗ₜ[ℂ] r)

theorem edgeWord_bare (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H))
    (hk : 0 < k) (hg : G.Connected) :
    IntegralSum.value TestIntegral.bare (φ.edgeWord a w r G hg hk q l) = 0 := by
  cases m with
  | zero => exact map_zero _
  | succ m => simp [edgeWord,map_sum,IntegralSum.value_single,TestIntegral.bare]

theorem edgeWord_zero (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H))
    (hk : 0 < k) (hg : G.Connected) :
    φ.edgeWord a w (0 : R) G hg hk q l = 0 := by
  cases m with
  | zero => rfl
  | succ m => simp [edgeWord]

def edgePolynomial (hk : 0 < k) (hg : G.Connected) :
    EdgeJets m (Fin k) H →ₗ[ℂ] Expansion H T σ R :=
  (basisMonomials _ ℂ).constr ℂ fun p =>
    φ.edgeWord a w r G hg hk (shiftWord p) (freeWord p)

theorem edgePolynomial_monomial (hk : 0 < k) (hg : G.Connected) (p : Powers m k H) (z : ℂ) :
    φ.edgePolynomial a w G r hk hg (monomial p z) =
      z • φ.edgeWord a w r G hg hk (shiftWord p) (freeWord p) := by
  have he := (basisMonomials _ ℂ).constr_basis ℂ
    (fun d => φ.edgeWord a w r G hg hk (shiftWord d) (freeWord d)) p
  rw [coe_basisMonomials] at he
  rw [show monomial p z = z • (monomial p (1 : ℂ)) by rw [← map_smul,smul_eq_mul,mul_one],
    map_smul,edgePolynomial,he]

theorem edgePolynomial_bare (hk : 0 < k) (hg : G.Connected) (P : EdgeJets m (Fin k) H) :
    IntegralSum.value TestIntegral.bare (φ.edgePolynomial a w G r hk hg P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,zero_add]
  | monomial p c => rw [edgePolynomial_monomial,map_smul,edgeWord_bare,smul_zero]

theorem edgePolynomial_zero (hk : 0 < k) (hg : G.Connected) (P : EdgeJets m (Fin k) H) :
    φ.edgePolynomial a w G (0 : R) hk hg P = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,hp,hq,zero_add]
  | monomial p c => rw [edgePolynomial_monomial,edgeWord_zero,smul_zero]

end TestField
end HTProof.Pairing
end

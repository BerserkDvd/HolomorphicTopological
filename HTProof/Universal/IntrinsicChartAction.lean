module

public import HTProof.Universal.IntrinsicFibre
public import HTProof.Universal.IntrinsicQuotientAction

/-!
# The action of a polynomial on the integrand of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let a set `C` of vertices of a
connected graph with defect edges be contracted. A polynomial in the holomorphic gradients at the
vertices and in the shifts of the edges outside `G[C]` acts on the integrand of the contracted
graph: the gradients act on the test form before the contraction, and the shifts on the propagators
(`onQuotient`).

* `integral_onQuotient`: at positive times the integral of the result over the configurations of the
  contracted graph converges absolutely for every polynomial. It is the linear functional
  `fibreDual` of `IntrinsicFibre.lean`.
* `chart_action`: in `IntrinsicQuotientAction.lean` the same integral is taken over the common
  position of the vertices in `C` and the positions of the other vertices. A change of variables
  which preserves the volume identifies the two.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MeasureTheory MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

/-- The integrand of the contracted graph at the configuration `z`, as a linear functional on the
polynomials in the gradients at the vertices and in the shifts of the edges outside `G[C]`. -/
def onQuotient (z : Config (outerMarks D C) h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r •
    quotientAt D G E C u a τ (merge (outerMarks D C) h t r s z)

/-- On a monomial this is the integrand `outerKernel` with the corresponding derivatives. -/
theorem onQuotient_monomial (d : G.InsertionVar C (h+r) →₀ ℕ)
    (z : Config (outerMarks D C) h t r s) :
    onQuotient D G E C u a τ z (monomial d 1) =
      outerKernel D G E C u a (outerTimes G C τ) (Finsupp.toMultiset d).toList z := by
  have he (x : Positions (Cᶜ.card+1) (h+r) (t+s)) :
      quotientAt D G E C u a τ x (monomial d 1) =
        quotientValue D G E C u a τ x (Finsupp.toMultiset d).toList :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [onQuotient,LinearMap.smul_apply,smul_eq_mul,he,quotientValue,outerKernel,positionKernel]
  exact (mul_assoc _ _ _).symm

/-- The integral over the configurations of the contracted graph converges absolutely for every
polynomial, and it is `fibreDual`. -/
theorem integral_onQuotient (hg : G.Connected) (had : E ⊆ G.edgeSet D)
    (hn : C.Nonempty) (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    Integrable (fun z => onQuotient D G E C u a τ z P) ∧
      (∫ z, onQuotient D G E C u a τ z P) = fibreDual D G E C u a (outerTimes G C τ) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have he : monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh : fibreDual D G E C u a (outerTimes G C τ) (monomial d 1) =
        ∫ z, outerKernel D G E C u a (outerTimes G C τ) (Finsupp.toMultiset d).toList z :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    simp only [he,map_smul,smul_eq_mul,onQuotient_monomial,integral_const_mul,hh,and_true]
    exact (outer_integrable D G E C u a hg had hn ha (outerTimes G C τ)
      (fun e => ht (G.outerEdge C e)) _).const_mul _
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1,by rw [integral_add hP.1 hQ.1,hP.2,hQ.2]⟩

/-- **The change of variables**: the integral over the common position of the vertices in `C` and
over the positions of the other vertices is the integral over the configurations of the contracted
graph, if the map `φ` between the two preserves the volume and the positions. -/
theorem chart_action {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasureSpace W]
    (O : Orbit (innerMarks D C) h t r s W)
    (φ : (W × Spectators D C h t r s) ≃ᵐ Config (outerMarks D C) h t r s)
    (hv : MeasurePreserving φ volume volume)
    (he : ∀ z, merge (outerMarks D C) h t r s (φ z) = quotientPosition D C O z)
    (hg : G.Connected) (had : E ⊆ G.edgeSet D)
    (hn : C.Nonempty) (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    quotientIntegral D G E C u a τ O volume P = fibreDual D G E C u a (outerTimes G C τ) P := by
  rw [← (integral_onQuotient D G E C u a τ hg had hn ha ht P).2,← hv.integral_comp']
  simp only [onQuotient,he,quotientIntegral,quotientDensity]
  rfl

end HTProof.Graph.Defect.Intrinsic
end

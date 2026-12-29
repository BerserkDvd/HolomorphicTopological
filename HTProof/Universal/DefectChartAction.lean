module

public import HTProof.Universal.DefectFibre
public import HTProof.Universal.DefectQuotientAction

/-!
# The integral over the positions of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `Γ` be a connected graph
with a vertex on the defect, and `C` a proper nonempty set of its vertices. At fixed positive times
a polynomial in the derivatives in the positions of the vertices and in the shifts of the edges
outside `Γ[C]` gives a function of the positions of the contracted graph `Γ(C)` (`onQuotient`). This
function is integrable, and its integral is the functional `fibreDual` at the polynomial
(`integral_onQuotient`).

The contribution of `C` to the anomaly is first obtained as an integral over the common translations
of the vertices in `C` and over the positions of the other vertices (`quotientIntegral`). These are
coordinates of the positions of `Γ(C)`. If they preserve the measure, the integral is again
`fibreDual` (`chart_action`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

/-- The function of the positions `z` of the contracted graph which is given by a polynomial in the
derivatives, at the times `τ` of the edges outside `Γ[C]`. -/
def onQuotient (z : Config (outerMarks D C) h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r •
    quotientAt D G C u a τ (merge (outerMarks D C) h t r s z)

/-- For a monomial the function `onQuotient` is `outerKernel`. -/
theorem onQuotient_monomial (d : G.InsertionVar C (h+r) →₀ ℕ)
    (z : Config (outerMarks D C) h t r s) :
    onQuotient D G C u a τ z (monomial d 1) =
      outerKernel D G C u a (outerTimes G C τ) (Finsupp.toMultiset d).toList z := by
  have he (x : Positions (Cᶜ.card+1) (h+r) (t+s)) :
      quotientAt D G C u a τ x (monomial d 1) =
        quotientValue D G C u a τ x (Finsupp.toMultiset d).toList :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [onQuotient,LinearMap.smul_apply,smul_eq_mul,he,quotientValue,outerKernel,positionKernel]
  exact (mul_assoc _ _ _).symm

/-- **The integral over the positions of the contracted graph** converges absolutely and is given by
`fibreDual`. -/
theorem integral_onQuotient (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    Integrable (fun z => onQuotient D G C u a τ z P) ∧
      (∫ z, onQuotient D G C u a τ z P) = fibreDual D G C u a (outerTimes G C τ) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have he : monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh : fibreDual D G C u a (outerTimes G C τ) (monomial d 1) =
        ∫ z, outerKernel D G C u a (outerTimes G C τ) (Finsupp.toMultiset d).toList z :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    simp only [he,map_smul,smul_eq_mul,onQuotient_monomial,integral_const_mul,hh,and_true]
    exact (outer_integrable D G C u a hg hd hc hn hp ha (outerTimes G C τ)
      (fun e => ht (G.outerEdge C e)) _).const_mul _
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1,by rw [integral_add hP.1 hQ.1,hP.2,hQ.2]⟩

/-- **The integral in other coordinates.** Let `E` be a change of coordinates from the common
translations of the vertices in `C` and the positions of the other vertices to the positions of the
contracted graph. If `E` preserves the measure, the integral `quotientIntegral` is equal to
`fibreDual`. -/
theorem chart_action {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasureSpace W]
    (O : Orbit (innerMarks D C) h t r s W)
    (E : (W × Spectators D C h t r s) ≃ᵐ Config (outerMarks D C) h t r s)
    (hv : MeasurePreserving E volume volume)
    (he : ∀ z, merge (outerMarks D C) h t r s (E z) = quotientPosition D C O z)
    (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    quotientIntegral D G C u a τ O volume P = fibreDual D G C u a (outerTimes G C τ) P := by
  rw [← (integral_onQuotient D G C u a τ hg hd hc hn hp ha ht P).2,← hv.integral_comp']
  simp only [onQuotient,he,quotientIntegral,quotientDensity]
  rfl

end HTProof.Graph.Defect
end

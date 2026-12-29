module

public import HTProof.Universal.DefectRimIntegral
public import HTProof.Universal.DefectRimFibre

/-!
# The integral over the positions of the contracted graph with a marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The differential of the Schwinger
time of an edge `j` outside the set `C` of vertices is inserted into the integrand of the contracted
graph. The integral `quotientIntegral` is taken over the orbit, the space of the common translations
of the vertices in `C`, and over the positions of the other vertices. The functional `fibreDual` is
the integral over the positions of the vertices of the contracted graph. By `chart_action` the two
agree on every polynomial, if the two kinds of coordinates are related by a map which preserves the
volume, as in `DefectRootMeasure.lean`. For each polynomial the integral converges absolutely
(`integral_onQuotient`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (j : Fin (G.edgeSet C)ᶜ.card)

open MeasureTheory MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

/-- The integrand of the contracted graph with the marked edge `j` at the positions `z` of its
vertices, as a functional on polynomials. -/
def onQuotient (z : Config (outerMarks D C) h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r •
    quotientAt D G C j u a τ (merge (outerMarks D C) h t r s z)

/-- On a monomial the functional `onQuotient` is the integrand `outerKernel`. -/
theorem onQuotient_monomial (d : G.InsertionVar C (h+r) →₀ ℕ)
    (z : Config (outerMarks D C) h t r s) :
    onQuotient D G C j u a τ z (monomial d 1) =
      outerKernel D G C j u a (outerTimes G C τ) (Finsupp.toMultiset d).toList z := by
  have he (x : Positions (Cᶜ.card+1) (h+r) (t+s)) :
      quotientAt D G C j u a τ x (monomial d 1) =
        quotientValue D G C j u a τ x (Finsupp.toMultiset d).toList :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [onQuotient,LinearMap.smul_apply,smul_eq_mul,he,quotientValue,outerKernel,positionKernel]
  exact (mul_assoc _ _ _).symm

/-- For every polynomial the integral over the positions of the contracted graph converges
absolutely, and it is `fibreDual`. -/
theorem integral_onQuotient (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    Integrable (fun z => onQuotient D G C j u a τ z P) ∧
      (∫ z, onQuotient D G C j u a τ z P) = fibreDual D G C j u a (outerTimes G C τ) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have he : monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh : fibreDual D G C j u a (outerTimes G C τ) (monomial d 1) =
        ∫ z, outerKernel D G C j u a (outerTimes G C τ) (Finsupp.toMultiset d).toList z :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    simp only [he,map_smul,smul_eq_mul,onQuotient_monomial,integral_const_mul,hh,and_true]
    exact (outer_integrable D G C j u a hg hd hc hn hp ha (outerTimes G C τ)
      (fun e => ht (G.outerEdge C e)) _).const_mul _
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1,by rw [integral_add hP.1 hQ.1,hP.2,hQ.2]⟩

/-- **Change of coordinates.** Let `E` be a map which preserves the volume and gives the positions
of the contracted graph from the point of the orbit and the positions of the vertices outside `C`.
Then `quotientIntegral` is `fibreDual`. -/
theorem chart_action {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasureSpace W]
    (O : Orbit (innerMarks D C) h t r s W)
    (E : (W × Spectators D C h t r s) ≃ᵐ Config (outerMarks D C) h t r s)
    (hv : MeasurePreserving E volume volume)
    (he : ∀ z, merge (outerMarks D C) h t r s (E z) = quotientPosition D C O z)
    (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    quotientIntegral D G C j u a τ O volume P = fibreDual D G C j u a (outerTimes G C τ) P := by
  rw [← (integral_onQuotient D G C j u a τ hg hd hc hn hp ha ht P).2,← hv.integral_comp']
  simp only [onQuotient,he,quotientIntegral,quotientDensity]
  rfl


end HTProof.Graph.Defect.Rim
end

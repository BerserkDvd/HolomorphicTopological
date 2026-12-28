module

public import HTProof.Universal.DefectRimFlux

/-!
# The cut polynomial on the quotient surface

Section 7, U7. Integrate each exterior clock on the same cube, then sum
them to form a single surface operation on the quotient.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Function MvPolynomial
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s)) {L : ℝ}

def side (L : ℝ) (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ)
    (j : Fin (G.edgeSet C)ᶜ.card) (τ : Times (G.edgeSet C)ᶜ.card) :=
  fibreDual D G C j u a (update τ j L) P

def degree (h t r s : ℕ) := (h+t)*(Cᶜ.card+1) + (r+s)*(outerMarks D C)ᶜ.card

def outerValue (L : ℝ) (w : List (G.InsertionVar C (h+r))) :=
  surface (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) L

def contracted (L : ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    outerValue D G C u a L (Finsupp.toMultiset d).toList

theorem side_integral (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (ha : IsTestData a) (hL : 0 < L)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    (∀ j, IntegrableOn (side D G C u a L P j) (cube (G.edgeSet C)ᶜ.card L)) ∧
      (∑ j, ∫ τ in cube (G.edgeSet C)ᶜ.card L, side D G C u a L P j τ) =
        -(L : ℂ) * ((-1 : ℂ)^degree D C h t r s * contracted D G C u a L P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    let w := (Finsupp.toMultiset b).toList
    let v := (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    let y := partialJet (collapse C) (w.filterMap Sum.getLeft?) a
    have he : monomial b c = c • monomial b (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh (j τ) : side D G C u a L (monomial b c) j τ =
        c * frozenFlow (outerMarks D C) (G.contract C) v y L j τ := by
      rw [side,he,map_smul,smul_eq_mul]
      exact congrArg (c * ·) (Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ
        (fun d => ∫ z, outerKernel D G C j u a (update τ j L) (Finsupp.toMultiset d).toList z) b)
    have hv : contracted D G C u a L (monomial b 1) = outerValue D G C u a L w :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ b
    refine ⟨fun j => ?_,?_⟩
    · simp_rw [show side D G C u a L (monomial b c) j =
        fun τ => c * frozenFlow (outerMarks D C) (G.contract C) v y L j τ from funext (hh j)]
      exact (frozen_integrable _ _ _ _ (G.connected_contract C hg hn) (outer_marked C hd)
        hc (ha.partialJet _ _) hL j).const_mul _
    · simp only [hh,integral_const_mul,← Finset.mul_sum]
      rw [frozen_sum _ _ _ _ hL,he,map_smul,smul_eq_mul,hv]
      change c * (-(L : ℂ) * ((-1 : ℂ)^degree D C h t r s * outerValue D G C u a L w)) = _
      ring
  | add P Q hP hQ =>
    have he (j) : side D G C u a L (P + Q) j =
        side D G C u a L P j + side D G C u a L Q j := by ext1; simp [side]
    simp only [he,Pi.add_apply,integral_add (hP.1 _) (hQ.1 _),Finset.sum_add_distrib,
      hP.2,hQ.2,map_add,mul_add,and_true]
    exact fun j => (hP.1 j).add (hQ.1 j)

end HTProof.Graph.Defect.Rim
end

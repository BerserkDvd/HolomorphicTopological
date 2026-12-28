module

public import HTProof.Universal.IntrinsicPlaneFibre
public import HTProof.Universal.DefectClockAction

/-!
# Integrating the two-species exterior clocks

Section 7, U8(d). Positive-time substitution extends to the full
exterior cube for every proper cut. Each operator word integrates
against its own contracted graph density.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MeasureTheory BoxTrace MvPolynomial Filter Topology
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  {L : ℝ}

def graphValue (L : ℝ) := ∫ t' in cube m L, positionFibre D G E u a t'

def outerValue (L : ℝ) (w : List (G.InsertionVar C (h+r))) :=
  graphValue (outerMarks D C) (G.contract C) (outerSpecies G E C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) L

def contracted (L : ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    outerValue D G E C u a L (Finsupp.toMultiset d).toList

theorem contracted_integral (hg : G.Connected) (hd : D.Nonempty) (had : E ⊆ G.edgeSet D)
    (hp₀ : 0 < h+t) (hc : 0 < r+s)
    (hp : C ≠ Finset.univ) (ha : IsTestData a) (hL : 0 < L)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) (hn : C.Nonempty ∨ P = 0) :
    IntegrableOn (fun t' => fibreDual D G E C u a t' P) (cube (G.edgeSet C)ᶜ.card L) ∧
      (∫ t' in cube (G.edgeSet C)ᶜ.card L, fibreDual D G E C u a t' P) =
        contracted D G E C u a L P := by
  rcases hn with hn|rfl
  case inr => simp
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    let w := (Finsupp.toMultiset d).toList
    have he : monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh (t') : fibreDual D G E C u a t' (monomial d 1) =
        ∫ z, outerKernel D G E C u a t' w z :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    have hv : contracted D G E C u a L (monomial d 1) = outerValue D G E C u a L w :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    simp only [he,map_smul,smul_eq_mul,integral_const_mul,hh,hv]
    refine ⟨?_,rfl⟩
    exact (positionFibre_integrable _ _ (outerSpecies G E C) (G.outerWord C u ++ w.filterMap Sum.getRight?).get _
      (outer_positive G C hg hn hp) (G.connected_contract C hg hn)
      (outer_marked C hd) (outer_allowed had) hp₀ hc (ha.partialJet (collapse C) (w.filterMap Sum.getLeft?)) hL).const_mul _
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1,by rw [integral_add hP.1 hQ.1,hP.2,hQ.2]⟩

theorem contracted_word (hg : G.Connected) (hd : D.Nonempty) (had : E ⊆ G.edgeSet D)
    (hp₀ : 0 < h+t) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (hL : 0 < L)
    (w : List (G.InsertionVar C (h+r))) :
    contracted D G E C u a L (variablesOf w) = outerValue D G E C u a L w := by
  rw [← (contracted_integral D G E C u a hg hd had hp₀ hc hp ha hL _ (.inl hn)).2]
  simp_rw [fibre_word D G E C u a ha]
  rfl

end HTProof.Graph.Defect.Intrinsic
end

module

public import HTProof.Universal.DefectCutOperator

/-!
# The value of a contracted graph at a scale

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). `graphValue` is the integral of
a graph with vertices on the defect, first over the positions and then over the times in `(0, L]`.
For a connected graph with an edge and a vertex on the defect the integral over the times converges
absolutely (`positionFibre_integrable`).

Let `C` be a proper nonempty set of vertices of such a graph `Γ`. `contracted` is the linear
functional on the polynomials in the derivatives in the positions of the vertices and in the shifts
of the edges outside `Γ[C]`, whose value at a word of derivatives is the value of the contracted
graph `Γ(C)` with these derivatives (`contracted_word`). It is the integral over the times of the
action of the polynomial at fixed times, and this integral converges absolutely
(`contracted_integral`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory BoxTrace MvPolynomial Filter Topology
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  {L : ℝ}

/-- The integral of the graph, first over the positions and then over the times in `(0, L]`. -/
def graphValue (L : ℝ) := ∫ t' in cube m L, positionFibre D G u a t'

/-- The value at the scale `L` of the contracted graph `Γ(C)`, for a word `w` of derivatives in the
positions of the vertices of `Γ` and in the shifts of the edges outside `Γ[C]`. -/
def outerValue (L : ℝ) (w : List (G.InsertionVar C (h+r))) :=
  graphValue (outerMarks D C) (G.contract C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) L

/-- The linear functional on the polynomials in the derivatives in the positions of the vertices of
`Γ` and in the shifts of the edges outside `Γ[C]`, which sends a monomial to the value of the
contracted graph at the scale `L` with these derivatives. -/
def contracted (L : ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    outerValue D G C u a L (Finsupp.toMultiset d).toList

/-- **The integral over the times converges absolutely**, after the integration over the
positions. -/
theorem positionFibre_integrable (hm : 0 < m) (hg : G.Connected) (hd : D.Nonempty)
    (hc : 0 < r+s) (ha : IsTestData a) (hL : 0 < L) :
    IntegrableOn (positionFibre D G u a) (cube m L) := by
  cases m with
  | zero => omega
  | succ m => exact (test_converges u hg hd hc ha).absolute hL

/-- **The integral over the times of the action at fixed times** converges absolutely and is the
functional `contracted`. -/
theorem contracted_integral (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hp : C ≠ Finset.univ) (ha : IsTestData a) (hL : 0 < L)
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) (hn : C.Nonempty ∨ P = 0) :
    IntegrableOn (fun t' => fibreDual D G C u a t' P) (cube (G.edgeSet C)ᶜ.card L) ∧
      (∫ t' in cube (G.edgeSet C)ᶜ.card L, fibreDual D G C u a t' P) =
        contracted D G C u a L P := by
  rcases hn with hn|rfl
  case inr => simp
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    let w := (Finsupp.toMultiset d).toList
    have he : monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul,smul_eq_mul,mul_one]
    have hh (t') : fibreDual D G C u a t' (monomial d 1) =
        ∫ z, outerKernel D G C u a t' w z :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    have hv : contracted D G C u a L (monomial d 1) = outerValue D G C u a L w :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    simp only [he,map_smul,smul_eq_mul,integral_const_mul,hh,hv]
    refine ⟨?_,rfl⟩
    exact (positionFibre_integrable _ _ (G.outerWord C u ++ w.filterMap Sum.getRight?).get _
      (outer_positive G C hg hn hp) (G.connected_contract C hg hn)
      (outer_marked C hd) hc (ha.partialJet (collapse C) (w.filterMap Sum.getLeft?)) hL).const_mul _
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1,by rw [integral_add hP.1 hQ.1,hP.2,hQ.2]⟩

/-- At the product of the derivatives in the word `w` the functional `contracted` is the value
`outerValue` of the contracted graph with these derivatives. -/
theorem contracted_word (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s)
    (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a) (hL : 0 < L)
    (w : List (G.InsertionVar C (h+r))) :
    contracted D G C u a L (variablesOf w) = outerValue D G C u a L w := by
  rw [← (contracted_integral D G C u a hg hd hc hp ha hL _ (.inl hn)).2]
  simp_rw [fibre_word D G C u a ha]
  rfl

/-- The integral over a box of times does not change if the times are numbered in another way. Here
the times are between `c` and `L`. -/
theorem index_window {p : ℕ} {I : Type} [Fintype I] (σ : Fin p ≃ I)
    (c L : ℝ) (g : (Fin p → ℝ) → ℂ) :
    (∫ u in region (fun _ : I => c) (fun _ => L), g (u ∘ σ)) =
      ∫ t' in Set.Icc (fun _ => c) (fun _ => L), g t' :=
  (BoxTrace.region_reindex σ c L g).2.trans (integral_region_eq _ _ _)

end HTProof.Graph.Defect
end

module

public import HTProof.Universal.IntrinsicPlaneFibre
public import HTProof.Universal.DefectClockAction

/-!
# The integral of the contracted graph over its times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The integral of a graph with
defect edges over the positions and over the times in `(0,L]` is `graphValue`. Let a set `C` of
vertices be contracted. A monomial in the gradients at the vertices and in the shifts of the edges
outside `G[C]` gives the integral of the contracted graph with the corresponding derivatives
(`outerValue`), and `contracted` is the linear functional on polynomials with these values.

* `contracted_integral`: the functional `fibreDual` at fixed times, applied to a polynomial, is
  integrable over the times in `(0,L]`, and its integral is `contracted`. Here the graph is
  connected with a vertex on the defect, `C` is a nonempty proper subset of the vertices, and the
  defect has positive dimension and is smaller than the bulk. After the contraction all vertices can
  be on the defect.
* `contracted_word`: the value on a monomial which is given by a word in any order.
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

/-- The integral of a graph with defect edges `E` over the positions and over the times in `(0,L]`,
for the test form `a` and the derivatives `u` in the shifts. -/
def graphValue (L : ℝ) := ∫ t' in cube m L, positionFibre D G E u a t'

/-- The integral of the contracted graph for a word `w` in the gradients at the vertices and in the
shifts of the edges outside `G[C]`. The gradients in `w` act on the test form before the
contraction, and the shifts in `w` are further derivatives in the shifts. -/
def outerValue (L : ℝ) (w : List (G.InsertionVar C (h+r))) :=
  graphValue (outerMarks D C) (G.contract C) (outerSpecies G E C)
    (G.outerWord C u ++ w.filterMap Sum.getRight?).get
    (partialJet (collapse C) (w.filterMap Sum.getLeft?) a) L

/-- The linear functional on polynomials in the gradients at the vertices and in the shifts of the
edges outside `G[C]` whose value on a monomial is the integral `outerValue` of the contracted
graph. -/
def contracted (L : ℝ) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    outerValue D G E C u a L (Finsupp.toMultiset d).toList

/-- **The integral over the times of the contracted graph** converges absolutely for every
polynomial `P`, and it is `contracted`. If `P` is not zero, the set `C` must not be empty. -/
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

/-- The value of `contracted` on the monomial of a word `w` is `outerValue`, whatever the order of
the variables in `w` is. -/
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

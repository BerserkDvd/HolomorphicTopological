module

public import HTProof.Fields.Wall.StepField
public import HTProof.Fields.Wall.WallSums
public import HTProof.Universal.Wall.SmoothLetters

/-!
# The sums over graphs in which the additional letters are functions

Layer D, for statement D13 of `SPEC.md`. For `q : Quantity` the sum `q.letters` is the action or the
anomaly of the words without the letters `e`, where every letter `P(∂) e` gives the function
`letterWeight` of the position of its vertex. The numbers of the graphs with these functions are
`q.bulkLetterGraph` for the vertices in the bulk, `q.wallLetterGraph` for the vertices on the wall,
and `q.letterDiagram` for vertices of both kinds.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Pairing Pairing.Operator Pairing.Operator.PairingData Pairing.Defect Pairing.Defect.Intrinsic
open Pairing.Defect.Intrinsic.Wall TensorProduct Koszul
open Graph.Defect.Intrinsic (Diagram)
open scoped Classical

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t : ℕ}

namespace Pairing.Defect.Intrinsic.Wall

/-- The derivatives in the letters `e` at the vertices of a tuple of words. -/
def tupleLetters {β : Type} {n H : ℕ} (l : β → List (MvPolynomial (Fin H) ℂ)) (e : Fin n → β) :
    ℕ → List (MvPolynomial (Fin H) ℂ) := fun v => if hv : v < n then l (e ⟨v, hv⟩) else []

variable (b : StepFamily ι (h+0) R) (y : StepFamily (Label ι κ 0) h R)

/-- The derivatives in the letters `e` in front of a word of the bulk. -/
def bulkLetters (i : b.core.Index) : List (MvPolynomial (Fin (h+0)) ℂ) :=
  List.ofFn (b.word i).jet

/-- The derivatives in the letters `e` in front of a word on the wall. -/
def wallLetters (i : y.core.Index) : List (MvPolynomial (Fin (h+0)) ℂ) :=
  List.ofFn (y.word i).jet

/-- The number of the letters `e` in a tuple of words. -/
def letterCount {n : ℕ} (e : Fin (n+1) → b.Index ⊕ y.Index) : ℕ :=
  ∑ i, Sum.elim (fun k => (b.word k).len) (fun k => (y.word k).len) (e i)

end Pairing.Defect.Intrinsic.Wall

namespace Quantity

variable [Ring R] [Algebra ℂ R] {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  (q : Quantity) (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J)
  (ℏ : R) (b : StepFamily ι (h+0) R) (y : StepFamily (Label ι κ 0) h R) (j : ℂ)
  (E : Space (h+0) (t+1) → ℂ) (N : ℕ) (L : ℝ)

/-- The value or the anomaly of a graph in the bulk with the functions of the letters of the tuple
`e` of words. -/
abbrev bulkLetterGraph {n : ℕ} (e : Fin n → b.core.Index) : TestIntegral (h+0) (t+1) → ℂ :=
  q.graph (lettersMap L j E (tupleLetters (bulkLetters b) e))
    (lettersDifferential L j E (tupleLetters (bulkLetters b) e)) L

/-- The value or the anomaly of a graph with vertices of both kinds with the functions of the
letters. -/
abbrev letterDiagram {n : ℕ} (e : Fin n → b.core.Index ⊕ y.core.Index) : Diagram h t 0 1 → ℂ :=
  q.diagram (lettersMap L j E (tupleLetters (Sum.elim (bulkLetters b) (wallLetters y)) e))
    (lettersDifferential L j E (tupleLetters (Sum.elim (bulkLetters b) (wallLetters y)) e)) L

/-- The value or the anomaly of a graph on the wall with the functions of the letters. -/
abbrev wallLetterGraph {n : ℕ} (e : Fin n → y.core.Index) : TestIntegral h t → ℂ :=
  q.graph
    (weightMap fun v x => lettersWeight L j E (tupleLetters (wallLetters y) e v) (wallPoint x))
    (weightDifferential
      (fun v x => lettersWeight L j E (tupleLetters (wallLetters y) e v) (wallPoint x))
      fun v => spaceSlope fun x =>
        lettersWeight L j E (tupleLetters (wallLetters y) e v) (wallPoint x)) L

/-- **The sum over the graphs of the words without the letters `e`**, where these letters are
functions of the positions of the vertices. -/
def letters : Response σ R :=
  graphSum G φ ℏ b.core (fun _ e => q.bulkLetterGraph b j E L e) (q.order (h+0+(t+1))) N +
    graphSum (theory G.odd A 0) (test G.odd A φ ψ) ℏ y.core
      (fun _ e => q.wallLetterGraph y j E L e) (q.order (h+t)) N +
    mixedSum φ ψ ℏ b.core y.core (fun _ e => q.letterDiagram b y j E L e)
      (q.orientation h t 0 1) N

end Quantity
end HTProof
end

module

public import HTProof.Universal.GraphExteriorSymbol
public import HTProof.Universal.IntrinsicContract
public import HTProof.Universal.IntrinsicSymbol

/-!
# Derivatives at the vertices of a subgraph as momenta

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `G`, and let `exteriorEdges C` be the graph with all vertices of `G` and only the edges
outside `G[C]`, in their order. Let `pieceTest` be the value of a linear functional on a test form
times the propagators of these edges, extended to all positions in the bulk. A word of holomorphic
derivatives in the positions of the vertices in `C` acts on this function of the positions like a
polynomial in the gradients of the test form and in the shifts of the edges (`edgeDual`). This
polynomial results from the monomial of the word by the substitution `λ_v ↦ λ_v + ∂_v` of U7 and
U8(d) (`momentumOperator`, `exterior_test`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Fin m → ℝ)

open MvPolynomial
variable (C : Finset (Fin n))

variable (ν : Fin (G.edgeSet C)ᶜ.card → ℝ)
  (L : Module.Dual ℂ (Grassmann (GraphDir n (G.edgeSet C)ᶜ.card (h+r) (t+s))))
  (q : List (Fin (G.edgeSet C)ᶜ.card × Fin (h+r)))
  {a : TestForm n (h+r) (t+s)} (ha : IsTestData a) (ht : ∀ e, 0 < ν e)

include ha ht in
/-- A word `l` of holomorphic derivatives in the positions of the vertices in `C` acts on the
function `edgeDual` of a polynomial `P` as follows: `P` is multiplied by the polynomial of `l` after
the substitution `momentumOperator`. -/
theorem exterior_operator (l : List (Fin C.card × Fin (h+r)))
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) (x : Fin n → Space (h+r) (t+s)) :
    positionWord (l.map (placeIndex C)) (fun y => edgeDual (G.exteriorEdges C) (outerSpecies G E C) ν L q a y P) x =
      edgeDual (G.exteriorEdges C) (outerSpecies G E C) ν L q a x (P * aeval (G.momentumOperator C) (variablesOf l)) := by
  induction l generalizing P with
  | nil => simp [positionWord,variablesOf]
  | cons i l ih =>
    have he : wirt (placeIndex C i).1 (placeIndex C i).2
        (fun y => edgeDual (G.exteriorEdges C) (outerSpecies G E C) ν L q a y P) =
        fun y => edgeDual (G.exteriorEdges C) (outerSpecies G E C) ν L q a y (P * G.momentumOperator C i) := by
      rw [momentum_exterior]
      exact funext fun y => (vertexSymbol_deriv (G.exteriorEdges C) (outerSpecies G E C) ν L q y ha _ ht P).2
    change positionWord (l.map (placeIndex C))
      (wirt (placeIndex C i).1 (placeIndex C i).2 _) x = _
    rw [he,ih,mul_assoc,show variablesOf (i::l) = MvPolynomial.X i * variablesOf l from rfl,map_mul (aeval (G.momentumOperator C)),aeval_X]

include ha ht in
/-- **Derivatives at the vertices in `C` as momenta.** The word `l` of holomorphic derivatives acts
on the test form times the propagators outside `G[C]` as the polynomial of `l` after the
substitution `momentumOperator`. -/
theorem exterior_test (l : List (Fin C.card × Fin (h+r))) (x : Fin n → Space (h+r) (t+s)) :
    positionWord (l.map (placeIndex C)) (pieceTest (G.exteriorEdges C) (outerSpecies G E C) ν L q a) x =
      edgeDual (G.exteriorEdges C) (outerSpecies G E C) ν L q a x (aeval (G.momentumOperator C) (variablesOf l)) := by
  have he : (fun y => edgeDual (G.exteriorEdges C) (outerSpecies G E C) ν L q a y 1) =
      pieceTest (G.exteriorEdges C) (outerSpecies G E C) ν L q a := by
    funext y
    simpa [edgeWordAt,variablesOf,partialJet_id_nil] using
      edgeDual_variables (G.exteriorEdges C) (outerSpecies G E C) ν L q y ha []
  simpa only [he,one_mul] using exterior_operator G E C ν L q ha ht l 1 x

end HTProof.Graph.Defect.Intrinsic
end

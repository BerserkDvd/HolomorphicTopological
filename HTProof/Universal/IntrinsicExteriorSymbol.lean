module

public import HTProof.Universal.IntrinsicSymbol

/-!
# Exterior momentum operators with intrinsic propagators

Section 7, U8(d). Keep every vertex and just the outside edges while
differentiating. This gives the momentum substitution used by HTProof
with exactly the inherited exterior edge order.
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

module

public import HTProof.Universal.GraphPositionSymbol

/-!
# Momentum operators for a cut

Section 7, U8(d). Keep every vertex and just the outside edges while
differentiating. This gives the momentum substitution used by HTProof
with exactly the inherited exterior edge order.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph
open Grassmann GraphDir
open scoped Classical
variable {n m H T : ℕ} (G : Graph n m) (τ : Fin m → ℝ)

open MvPolynomial
variable (C : Finset (Fin n))

def exteriorEdges : Graph n (G.edgeSet C)ᶜ.card where
  src e := G.src (G.outerEdge C e)
  tgt e := G.tgt (G.outerEdge C e)
  src_ne_tgt _ := G.src_ne_tgt _

def placeIndex (i : Fin C.card × Fin H) : Fin n × Fin H := ((innerVertex C i.1).val,i.2)

theorem momentum_exterior (i : Fin C.card × Fin H) :
    G.momentumOperator C i = (G.exteriorEdges C).vertexSymbol (placeIndex C i) := by
  unfold momentumOperator vertexSymbol
  dsimp only [placeIndex]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [incidence,lift,exteriorEdges,Fin.castSucc_inj,Complex.ofReal_sub,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,sub_smul]
  split <;> split <;> simp

variable (t : Fin (G.edgeSet C)ᶜ.card → ℝ)
  (L : Module.Dual ℂ (Grassmann (GraphDir n (G.edgeSet C)ᶜ.card H T)))
  (q : List (Fin (G.edgeSet C)ᶜ.card × Fin H))
  {a : TestForm n H T} (ha : IsTestData a) (ht : ∀ e, 0 < t e)

include ha ht in
theorem exterior_operator (l : List (Fin C.card × Fin H))
    (P : MvPolynomial (G.InsertionVar C H) ℂ) (x : Fin n → Space H T) :
    positionWord (l.map (placeIndex C)) (fun y => (G.exteriorEdges C).edgeDual t L q a y P) x =
      (G.exteriorEdges C).edgeDual t L q a x (P * aeval (G.momentumOperator C) (variablesOf l)) := by
  induction l generalizing P with
  | nil => simp [positionWord,variablesOf]
  | cons i l ih =>
    have he : wirt (placeIndex C i).1 (placeIndex C i).2
        (fun y => (G.exteriorEdges C).edgeDual t L q a y P) =
        fun y => (G.exteriorEdges C).edgeDual t L q a y (P * G.momentumOperator C i) := by
      rw [momentum_exterior]
      exact funext fun y => ((G.exteriorEdges C).vertexSymbol_deriv t L q y ha _ ht P).2
    change positionWord (l.map (placeIndex C))
      (wirt (placeIndex C i).1 (placeIndex C i).2 _) x = _
    rw [he,ih,mul_assoc,show variablesOf (i::l) = X i * variablesOf l from rfl,map_mul (aeval (G.momentumOperator C)),aeval_X]

include ha ht in
theorem exterior_test (l : List (Fin C.card × Fin H)) (x : Fin n → Space H T) :
    positionWord (l.map (placeIndex C)) ((G.exteriorEdges C).edgeTest t L q a) x =
      (G.exteriorEdges C).edgeDual t L q a x (aeval (G.momentumOperator C) (variablesOf l)) := by
  have he : (fun y => (G.exteriorEdges C).edgeDual t L q a y 1) =
      (G.exteriorEdges C).edgeTest t L q a := by
    funext y
    simpa [edgeWordAt,variablesOf,partialJet_id_nil] using
      (G.exteriorEdges C).edgeDual_variables t L q y ha []
  simpa only [he,one_mul] using G.exterior_operator C t L q ha ht l 1 x

end HTProof.Graph
end

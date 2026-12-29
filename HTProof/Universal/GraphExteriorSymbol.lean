module

public import HTProof.Universal.GraphPositionSymbol

/-!
# Derivatives in the positions of a set of vertices

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph. The graph `Graph.exteriorEdges` has the same vertices, and its edges are those which do not
have both ends in `C`. At positive times consider a test form times the propagators of this graph,
as a function of the positions. Its holomorphic derivatives in the positions of the vertices of `C`
are given by the polynomials `Graph.momentumOperator` (`Graph.exterior_test`). These are the
operators `λ_v + ∂_v` of U8(d).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph
open Grassmann GraphDir
open scoped Classical
variable {n m H T : ℕ} (G : Graph n m) (τ : Fin m → ℝ)

open MvPolynomial
variable (C : Finset (Fin n))

/-- The graph with all the vertices and with the edges which do not have both ends in `C`, in their
order. -/
def exteriorEdges : Graph n (G.edgeSet C)ᶜ.card where
  src e := G.src (G.outerEdge C e)
  tgt e := G.tgt (G.outerEdge C e)
  src_ne_tgt _ := G.src_ne_tgt _

/-- The vertex of the whole graph for a vertex of `C`, together with a holomorphic direction. -/
def placeIndex (i : Fin C.card × Fin H) : Fin n × Fin H := ((innerVertex C i.1).val,i.2)

/-- The polynomial `momentumOperator` of a vertex of `C` is `vertexSymbol` for the graph of the
edges outside of `C`. -/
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
/-- The derivatives along a word of directions at vertices of `C` multiply the polynomial by the
product of the polynomials `momentumOperator`. -/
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
/-- **The derivatives in the positions of the vertices of `C`** of a test form times the propagators
outside of `C` are the values of `edgeDual` at the products of the polynomials
`momentumOperator`. -/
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

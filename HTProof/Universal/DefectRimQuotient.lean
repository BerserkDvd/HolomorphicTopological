module

public import HTProof.Universal.DefectQuotient
public import HTProof.Universal.DefectRimCut

/-!
# The integrand of the contracted graph with a marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let the differential of the
Schwinger time of an edge `j` outside a set `C` of vertices be inserted into the integrand of a
graph. The statements are those of `DefectQuotient.lean` for this integrand. Where the vertices in
`C` are at the same point, the contracted test (`cutScalar`) is the integrand of the contracted
graph with this edge marked. Its iterated holomorphic derivatives in the positions of the vertices
in `C` are the values of the functional `quotientAt` on polynomials in the derivatives of the test
form and the derivatives in the shifts of the edges outside `C`, with the substitution
`momentumOperator` (`quotient_position`, `quotient_jet`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open Grassmann
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (j : Fin (G.edgeSet C)ᶜ.card)

/-- The functional `rimTop` of the contracted graph, for forms in which the differentials of the
positions of all vertices of the original graph occur. Those of the vertices in `C` are identified
first. -/
def diagTop (h t r s : ℕ) :
    Module.Dual ℂ (Grassmann (J n (G.edgeSet C)ᶜ.card h t r s)) :=
  rimTop (outerMarks D C) j h t r s ∘ₗ
    (ExteriorAlgebra.map (diagFrame D C (G.edgeSet C)ᶜ.card h t r s)).toLinearMap

/-- The contracted test is the integrand `edgeTest` of the graph with all vertices and the edges
outside `C`, for the functional `diagTop`. -/
theorem scalar_exterior {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
    (a : TestForm n (h+r) (t+s)) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    cutScalar D G C j u a τ =
      (G.exteriorEdges C).edgeTest (outerTimes G C τ) (diagTop D G C j h t r s) (G.outerWord C u) a := by
  funext x
  let p := (x,frozen (G.edgeSet C) τ)
  have hp : ∀ e, 0 < p.2 (G.outerEdge C e) := by
    change ∀ e, 0 < edgeTimes G C (frozen (G.edgeSet C) τ) e
    rw [times_frozen]
    exact fun _ => hτ _
  change outsideShift G C u p * rimTop (outerMarks D C) j h t r s (_ * cutPull D G C h t r s (outside D G C p)) = _
  rw [cut_outside D G C p hp,edgeTest,diagTop,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (ExteriorAlgebra.map _),diag_pos,zFactor_list]
  simp only [outsideShift,p,times_frozen,excise_point G C]

open MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
  (a : TestForm n (h+r) (t+s)) (τ : ↥(G.edgeSet C)ᶜ → ℝ)
  (x : Positions (Cᶜ.card+1) (h+r) (t+s))

/-- The integrand of the contracted graph with the marked edge `j` at the positions `x` and the
times `τ`, for a word `w` of holomorphic derivatives of the test form and of derivatives in the
shifts of the edges outside `C`. -/
def quotientValue (w : List (G.InsertionVar C (h+r))) :=
  let p := (x,outerTimes G C τ)
  (G.contract C).lift.zFactor (G.outerWord C u ++ w.filterMap Sum.getRight?).get p *
    rimTop (outerMarks D C) j h t r s (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialJet (collapse C) (w.filterMap Sum.getLeft?) a x) *
        product (outerMarks D C) (G.contract C) h t r s 0 p)

/-- The linear functional on the polynomials in the derivatives of the test form and the derivatives
in the shifts whose value on a monomial is `quotientValue`. -/
def quotientAt : Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    quotientValue D G C j u a τ x (Finsupp.toMultiset d).toList

/-- Where the vertices in `C` are at the same point, the integrand of the edges outside `C` is that
of the contracted graph. -/
theorem quotient_value (ht : ∀ i, 0 < τ i) (w : List (G.InsertionVar C (h+r))) :
    (G.exteriorEdges C).edgeWordAt (outerTimes G C τ) (diagTop D G C j h t r s)
        (G.outerWord C u) a (x ∘ collapse C) w = quotientValue D G C j u a τ x w := by
  have he (l : List (Fin n × Fin (h+r))) :
      partialPull (collapse C) (partialJet id l a (x ∘ collapse C)) =
        partialJet (collapse C) l a x := by
    rw [← partialJet_nil,partialJet_twice,Function.comp_id]
  simp only [edgeWordAt,edgeTest,diagTop,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (ExteriorAlgebra.map _),diag_pos,he,
    quotientValue,zFactor_list,diagonal_point]
  rw [diagonal_product D G C x (outerTimes G C τ) (fun e => ht (G.outerEdge C e))]

/-- Where the vertices in `C` are at the same point, the functional on polynomials given by the
integrand of the edges outside `C` is `quotientAt`. -/
theorem quotient_at (ht : ∀ i, 0 < τ i) :
    (G.exteriorEdges C).edgeDual (outerTimes G C τ) (diagTop D G C j h t r s)
      (G.outerWord C u) a (x ∘ collapse C) = quotientAt D G C j u a τ x := by
  apply (basisMonomials _ ℂ).ext
  intro b
  rw [edgeDual,quotientAt,Module.Basis.constr_basis,Module.Basis.constr_basis,quotient_value _ _ _ _ _ _ _ _ ht]

/-- Iterated derivatives of the contracted test in the positions of the vertices in `C`, where these
vertices are at the same point, are values of `quotientAt`. -/
theorem quotient_position (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    positionWord (l.map (placed C)) (cutScalar D G C j u a τ) (x ∘ collapse C) =
      quotientAt D G C j u a τ x (aeval (G.momentumOperator C) (variablesOf l)) := by
  rw [scalar_exterior D G C j u a τ ht,← quotient_at D G C j u a τ x ht]
  exact G.exterior_test C _ _ _ ha (fun _ => ht _) l _

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (O : Orbit (innerMarks D C) h t r s W) (z : W × Spectators D C h t r s)

/-- Iterated derivatives of the contracted test in the positions of the vertices in `C`, where these
vertices are at a point of the orbit `O`, are values of `quotientAt`. -/
theorem quotient_jet (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    placedJet D C (cutScalar D G C j u a τ) O l z =
      quotientAt D G C j u a τ (quotientPosition D C O z)
        (aeval (G.momentumOperator C) (variablesOf l)) := by
  rw [placedJet,quotient_place,quotient_position _ _ _ _ _ _ _ _ ha ht]


end HTProof.Graph.Defect.Rim
end

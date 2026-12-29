module

public import HTProof.Universal.DefectQuotient
public import HTProof.Universal.IntrinsicCutKernel
public import HTProof.Universal.IntrinsicDiagonal
public import HTProof.Universal.IntrinsicExteriorSymbol

/-!
# The action of the momenta on the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let a set `C` of vertices be contracted to one vertex. In statement U8(d) the momentum `λ_v` of a
vertex `v` in `C` acts by the derivative of the test form in the position of `v` and by the
derivatives `∂_v` in the shifts of the edges at `v` outside `C`. The file proves this at fixed
positive Schwinger times `τ` of the edges outside `C` and at fixed positions of the vertices of the
contracted graph.

* `quotientValue`: the integrand of the contracted graph for a word of derivatives of the test form
  and of derivatives in the shifts. It is the coefficient of all differentials in the derivative of
  the test form, with the positions of the vertices in `C` identified, times the propagators of the
  contracted graph. The linear functional on polynomials with these values is `quotientAt`.
* `quotient_jet`: let `cutScalar` be the function of all positions given by the test form and the
  propagators of the edges outside `C`. Its derivatives in the positions of the vertices in `C`, at
  a point where these coincide, are the values of `quotientAt` at the polynomials in which each
  momentum is replaced by the sum of its two actions (`Graph.momentumOperator`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
  (a : TestForm n (h+r) (t+s)) (τ : ↥(G.edgeSet C)ᶜ → ℝ)
  (x : Positions (Cᶜ.card+1) (h+r) (t+s))

/-- The integrand of the contracted graph at the positions `x` and the times `τ`, for a word `w` of
derivatives of the test form in the positions of the vertices of the graph, and of derivatives in
the shifts of the edges outside `C`. The derivatives of the word `u` in these shifts are included.
The derivatives of the test form are taken before the positions of the vertices in `C` are
identified. -/
def quotientValue (w : List (G.InsertionVar C (h+r))) :=
  let p := (x,outerTimes G C τ)
  (G.contract C).lift.zFactor (G.outerWord C u ++ w.filterMap Sum.getRight?).get p *
    coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialJet (collapse C) (w.filterMap Sum.getLeft?) a x) *
        product (outerMarks D C) (G.contract C) (outerSpecies G E C) h t r s 0 p)

/-- The linear functional on the polynomials in the derivatives of the test form and in the shifts
whose values on monomials are given by `quotientValue`. -/
def quotientAt : Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    quotientValue D G E C u a τ x (Finsupp.toMultiset d).toList

variable (had : E ⊆ G.edgeSet D)
  (ho : On (outerMarks D C) (x,outerTimes G C τ))

include had ho in
/-- The function `edgeWordAt` for the edges outside `C`, at positions which are the same for all
vertices in `C`, is the integrand `quotientValue` of the contracted graph, if the vertices of the
contracted graph in `outerMarks D C` are on the defect. -/
theorem quotient_value (ht : ∀ i, 0 < τ i) (w : List (G.InsertionVar C (h+r))) :
    edgeWordAt (G.exteriorEdges C) (outerSpecies G E C) (outerTimes G C τ) (diagTop D C _ h t r s)
        (G.outerWord C u) a (x ∘ collapse C) w = quotientValue D G E C u a τ x w := by
  have he (l : List (Fin n × Fin (h+r))) :
      partialPull (collapse C) (partialJet id l a (x ∘ collapse C)) =
        partialJet (collapse C) l a x := by
    rw [← partialJet_nil,partialJet_twice,Function.comp_id]
  simp only [edgeWordAt,pieceTest,diagTop,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (ExteriorAlgebra.map _),diag_pos,he,
    quotientValue,zFactor_list,diagonal_point]
  rw [diagonal_product D G E C had x (outerTimes G C τ) (fun e => ht (G.outerEdge C e)) ho]

include had ho in
/-- The equation `quotient_value` for the linear functionals on polynomials. -/
theorem quotient_at (ht : ∀ i, 0 < τ i) :
    edgeDual (G.exteriorEdges C) (outerSpecies G E C) (outerTimes G C τ) (diagTop D C _ h t r s)
      (G.outerWord C u) a (x ∘ collapse C) = quotientAt D G E C u a τ x := by
  apply (basisMonomials _ ℂ).ext
  intro b
  rw [edgeDual,quotientAt,Module.Basis.constr_basis,Module.Basis.constr_basis,quotient_value _ _ _ _ _ _ _ _ had ho ht]

include had ho in
/-- The derivatives of `cutScalar` in the positions of the vertices in `C`, at a point where these
positions coincide, are the values of `quotientAt` after the substitution `Graph.momentumOperator`
for the momenta. -/
theorem quotient_position (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    positionWord (l.map (placed C)) (cutScalar D G E C u a τ) (x ∘ collapse C) =
      quotientAt D G E C u a τ x (aeval (G.momentumOperator C) (variablesOf l)) := by
  rw [scalar_exterior D G E C u a τ ht,← quotient_at D G E C u a τ x had ho ht]
  exact exterior_test G E C _ _ _ ha (fun _ => ht _) l _

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (O : Orbit (innerMarks D C) h t r s W) (z : W × Spectators D C h t r s)

include had in
/-- **The action of the momenta on the contracted graph.** The derivatives of `cutScalar` in the
positions of the vertices in `C`, at the common position given by `z`, are the values of
`quotientAt` after the substitution for the momenta. -/
theorem quotient_jet (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    placedJet D C (cutScalar D G E C u a τ) O l z =
      quotientAt D G E C u a τ (quotientPosition D C O z)
        (aeval (G.momentumOperator C) (variablesOf l)) := by
  have hz : On (outerMarks D C) (quotientPosition D C O z,outerTimes G C τ) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    have hh := on_ambient D (combine D C h t r s (O.ρ z.1,z.2),outerTimes G C τ) v hv
    change (∀ a : Fin r, (place D C h t r s (O.ρ z.1,z.2) v).1 (Fin.natAdd h a) = 0) ∧
      (∀ b : Fin s, (place D C h t r s (O.ρ z.1,z.2) v).2 (Fin.natAdd t b) = 0) at hh
    rw [quotient_place] at hh
    exact hh
  rw [placedJet,quotient_place,quotient_position _ _ _ _ _ _ _ _ had hz ha ht]

end HTProof.Graph.Defect.Intrinsic
end

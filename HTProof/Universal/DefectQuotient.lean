module

public import HTProof.Universal.DefectCutKernel

/-!
# The integrand of the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Fix positive Schwinger times of
the edges outside a set `C` of vertices, that is, of those which do not have both ends in `C`.
Consider the integrand made of the test form and of the propagators of these edges, with the
differentials of the positions of the vertices in `C` identified (`cutScalar`). Where the vertices
in `C` are at the same point, it is the integrand of the graph `G.contract C`, in which they are
contracted to one vertex.

A holomorphic derivative in the position of a vertex in `C` acts on the test form and on the
propagators of the edges at this vertex which lie outside `C`. The propagator of an edge depends on
the difference of the positions of its two ends plus the shift, so its derivative in one of the
positions is, up to a sign, a derivative in the shift. This is the substitution `λ_v ↦ λ_v + ∂_v` of
U8(d) (`momentumOperator`). So an iterated derivative in the positions of the vertices in `C` is the
value of the functional `quotientAt` on a polynomial in the derivatives of the test form and the
derivatives in the shifts (`quotient_position`). This functional is given by the integrand of the
contracted graph.

The orbit (`Orbit`) is the space of the common translations of the vertices in `C`. If these
vertices are at a point of the orbit, the positions of the contracted graph are `quotientPosition`,
and `quotient_jet` is the same formula in these coordinates.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r))
  (a : TestForm n (h+r) (t+s)) (τ : ↥(G.edgeSet C)ᶜ → ℝ)
  (x : Positions (Cᶜ.card+1) (h+r) (t+s))

/-- The integrand of the contracted graph at the positions `x` and the times `τ`, for a word `w` of
holomorphic derivatives of the test form and of derivatives in the shifts of the edges outside
`C`. -/
def quotientValue (w : List (G.InsertionVar C (h+r))) :=
  let p := (x,outerTimes G C τ)
  (G.contract C).lift.zFactor (G.outerWord C u ++ w.filterMap Sum.getRight?).get p *
    coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialJet (collapse C) (w.filterMap Sum.getLeft?) a x) *
        product (outerMarks D C) (G.contract C) h t r s 0 p)

/-- The linear functional on the polynomials in the derivatives of the test form and the derivatives
in the shifts whose value on a monomial is the integrand `quotientValue`. -/
def quotientAt : Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    quotientValue D G C u a τ x (Finsupp.toMultiset d).toList

/-- Where the vertices in `C` are at the same point, the integrand of the edges outside `C` is that
of the contracted graph. -/
theorem quotient_value (ht : ∀ i, 0 < τ i) (w : List (G.InsertionVar C (h+r))) :
    (G.exteriorEdges C).edgeWordAt (outerTimes G C τ) (diagTop D C _ h t r s)
        (G.outerWord C u) a (x ∘ collapse C) w = quotientValue D G C u a τ x w := by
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
    (G.exteriorEdges C).edgeDual (outerTimes G C τ) (diagTop D C _ h t r s)
      (G.outerWord C u) a (x ∘ collapse C) = quotientAt D G C u a τ x := by
  apply (basisMonomials _ ℂ).ext
  intro b
  rw [edgeDual,quotientAt,Module.Basis.constr_basis,Module.Basis.constr_basis,quotient_value _ _ _ _ _ _ _ ht]

/-- **Derivatives in the positions of the vertices in `C`** of the integrand of the edges outside
`C`, where these vertices are at the same point: the functional `quotientAt` on the product of the
polynomials `momentumOperator`. -/
theorem quotient_position (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    positionWord (l.map (placed C)) (cutScalar D G C u a τ) (x ∘ collapse C) =
      quotientAt D G C u a τ x (aeval (G.momentumOperator C) (variablesOf l)) := by
  rw [scalar_exterior D G C u a τ ht,← quotient_at D G C u a τ x ht]
  exact G.exterior_test C _ _ _ ha (fun _ => ht _) l _

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (O : Orbit (innerMarks D C) h t r s W) (z : W × Spectators D C h t r s)

/-- The positions of the vertices of the contracted graph: those of the vertices outside `C`, and
last the point of the orbit at which the vertices in `C` are. -/
def quotientPosition : Positions (Cᶜ.card+1) (h+r) (t+s) :=
  Fin.snoc (fun i => place D C h t r s (O.ρ z.1,z.2) (outerVertex C i)) (O.e z.1)

/-- If the vertices in `C` are at a point of the orbit, the position of every vertex is that of its
image in the contracted graph. -/
theorem quotient_place :
    place D C h t r s (O.ρ z.1,z.2) = quotientPosition D C O z ∘ collapse C := by
  funext i
  rw [Function.comp_apply,quotientPosition]
  by_cases hi : i ∈ C
  · rw [(collapse_last C _).mpr hi,Fin.snoc_last,place_apply]
    obtain ⟨j,hj⟩ := (innerVertex C).surjective ⟨i,hi⟩
    rw [← show (innerVertex C j).val = i from congrArg Subtype.val hj,merge_combine,O.shift]
  · obtain ⟨j,hj⟩ := (outerVertex C).surjective ⟨i,Finset.mem_compl.mpr hi⟩
    rw [← show (outerVertex C j).val = i from congrArg Subtype.val hj,collapse_outer,Fin.snoc_castSucc]

/-- The formula of `quotient_position` if the vertices in `C` are at a point of the orbit. -/
theorem quotient_jet (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    placedJet D C (cutScalar D G C u a τ) O l z =
      quotientAt D G C u a τ (quotientPosition D C O z)
        (aeval (G.momentumOperator C) (variablesOf l)) := by
  rw [placedJet,quotient_place,quotient_position _ _ _ _ _ _ _ ha ht]

end HTProof.Graph.Defect
end

module

public import HTProof.Universal.IntrinsicCutKernel
public import HTProof.Universal.IntrinsicDiagonal
public import HTProof.Universal.DefectQuotient

/-!
# The pointwise quotient integrand of a two-species cluster

Section 7, U8(d). At every positive exterior time, the momentum
operator acts by ordinary test jets and exterior shifts on the actual
contracted graph. This formula still uses product coordinates on the
root and spectators.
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

def quotientValue (w : List (G.InsertionVar C (h+r))) :=
  let p := (x,outerTimes G C τ)
  (G.contract C).lift.zFactor (G.outerWord C u ++ w.filterMap Sum.getRight?).get p *
    coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialJet (collapse C) (w.filterMap Sum.getLeft?) a x) *
        product (outerMarks D C) (G.contract C) (outerSpecies G E C) h t r s 0 p)

def quotientAt : Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    quotientValue D G E C u a τ x (Finsupp.toMultiset d).toList

variable (had : E ⊆ G.edgeSet D)
  (ho : On (outerMarks D C) (x,outerTimes G C τ))

include had ho in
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
theorem quotient_at (ht : ∀ i, 0 < τ i) :
    edgeDual (G.exteriorEdges C) (outerSpecies G E C) (outerTimes G C τ) (diagTop D C _ h t r s)
      (G.outerWord C u) a (x ∘ collapse C) = quotientAt D G E C u a τ x := by
  apply (basisMonomials _ ℂ).ext
  intro b
  rw [edgeDual,quotientAt,Module.Basis.constr_basis,Module.Basis.constr_basis,quotient_value _ _ _ _ _ _ _ _ had ho ht]

include had ho in
theorem quotient_position (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    positionWord (l.map (placed C)) (cutScalar D G E C u a τ) (x ∘ collapse C) =
      quotientAt D G E C u a τ x (aeval (G.momentumOperator C) (variablesOf l)) := by
  rw [scalar_exterior D G E C u a τ ht,← quotient_at D G E C u a τ x had ho ht]
  exact exterior_test G E C _ _ _ ha (fun _ => ht _) l _

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (O : Orbit (innerMarks D C) h t r s W) (z : W × Spectators D C h t r s)

include had in
theorem quotient_jet (ha : IsTestData a) (ht : ∀ i, 0 < τ i)
    (l : List (Fin C.card × Fin (h+r))) :
    cutJet D G E C u a τ O l z =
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
  rw [cutJet,quotient_place,quotient_position _ _ _ _ _ _ _ _ had hz ha ht]

end HTProof.Graph.Defect.Intrinsic
end

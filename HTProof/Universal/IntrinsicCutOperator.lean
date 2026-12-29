module

public import HTProof.Universal.DefectRootMeasure
public import HTProof.Universal.IntrinsicChartAction

/-!
# The operator of a subgraph on the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). A set `C` of vertices acts on
the contracted graph `G(C)` by a polynomial in the holomorphic gradients at the vertices and in the
shifts of the edges outside `G[C]` (`cutOperator`). It is the polynomial of `G[C]` in its momenta,
with a sign and a normalization, after the substitution `λ_v ↦ λ_v + ∂_v` of U7 and U8(d)
(`momentumOperator`). It is zero unless `G[C]` is connected and `τ(G[C]) = 0`. If a vertex of `C` is
on the defect, the polynomial is `markedPoly`, also if all of them are. Otherwise it is the one of a
Laman graph in the bulk.

Let `C` be a proper subset of the vertices with a connected induced graph. The theorem
`positive_insertion` states that at positive times of the edges outside `G[C]` the contribution of
`C` to the limit of the lower faces is the action of this operator on the integrand of the
contracted graph, integrated over the positions. The defect has positive dimension and is smaller
than the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (C : Finset (Fin n))

open MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r))

/-- The operator of the set `C` of vertices: the polynomial of the induced graph `G[C]`, with the
derivatives `u` in the shifts, after the substitution `momentumOperator`, with its sign and
normalization. It is zero unless `G[C]` is connected and `τ(G[C]) = 0`. -/
def cutOperator (t : ℕ) (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) : MvPolynomial (G.InsertionVar C (h+r)) ℂ :=
  if ht : tau D G E C h t r s = 0 ∧ C.Nonempty ∧ (G.induced C).Connected then
    if hd : (innerMarks D C).Nonempty then
      (insertionOrientation D G E C h t r s * (vertexFactor h)⁻¹) •
        aeval (G.momentumOperator C) (markedPoly (innerMarks D C) (G.induced C) (innerSpecies G E C)
          (G.innerWord C u) t ht.2.2 hd (inner_allowed D G E C had) hc)
    else if (G.induced C).Laman (h+r) (t+s) then
      (insertionOrientation D G E C h t r s * (-1 : ℂ)^((h+r+(t+s))*(C.card-1))) •
        G.insertionPoly C (t+s) u
    else 0
  else 0

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

/-- **The contribution of a connected proper subgraph** at fixed positive times `τ` of the other
edges is the action of its operator on the contracted graph. -/
theorem positive_insertion (hp₀ : 0 < h+t) (hc : 0 < r+s) (hb : B ∈ d.connectedCuts)
    (τ : ↥(d.G.edgeSet B)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion B τ = fibreDual d.D d.G d.E B d.q d.a (outerTimes d.G B τ)
      (cutOperator d.D d.G d.E B d.q t d.allowed hc) := by
  obtain ⟨_,hg⟩ := d.mem_cuts.mp hb
  by_cases ht : tau d.D d.G d.E B h t r s = 0 ∧ B.Nonempty
  case neg =>
    rw [insertion,dite_eq_right (fun h => ht ⟨h.1,h.2.1⟩),
      cutOperator,dite_eq_right (fun h => ht ⟨h.1,h.2.1⟩),map_zero]
  rw [cutOperator,dite_eq_left ⟨ht.1,ht.2,hg⟩]
  by_cases hd : (innerMarks d.D B).Nonempty
  · obtain ⟨v,hv⟩ := hd
    rw [dite_eq_left (show (innerMarks d.D B).Nonempty from ⟨v,hv⟩),map_smul,smul_eq_mul,
      d.quotient_marked B hp₀ hc ht.1 hg hv τ hτ]
    exact congrArg (_ * ·) (chart_action d.D d.G d.E B d.q d.a τ _ _
      (markedChart_volume d.D B ⟨v,hv⟩) (markedChart_eq d.D B hv)
      d.connected d.allowed ht.2 d.test hτ _)
  · rw [dite_eq_right hd]
    have he := Finset.not_nonempty_iff_eq_empty.mp hd
    obtain ⟨A,ho⟩ : ∃ A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s)),
        ∀ z, A.e z = z := by
      rw [he]
      obtain ⟨v⟩ := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr ht.2)
      obtain ⟨A,_,ho⟩ := bulkOrbit_exists (h := h) (t := t) (r := r) (s := s) v
      exact ⟨A,ho⟩
    rw [d.quotient_bulk B hp₀ hc ht.1 hg he A ho τ hτ,
      chart_action d.D d.G d.E B d.q d.a τ A _ (bulkChart_volume d.D B he)
        (bulkChart_eq d.D B he A ho) d.connected d.allowed ht.2 d.test hτ]
    split <;> simp

end Diagram

end HTProof.Graph.Defect.Intrinsic
end

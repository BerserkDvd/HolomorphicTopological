module

public import HTProof.Universal.DefectChartAction
public import HTProof.Universal.DefectRootMeasure

/-!
# The polynomial of an induced subgraph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `Γ` with vertices on the defect. `cutOperator` is the factor `σ(Γ, C) I_{Γ[C]}(λ+∂; z)` of
the term of `C` in U8(d): a polynomial in the derivatives in the positions of the vertices of `Γ`,
which act on the test form, and in the shifts of the edges outside `Γ[C]`. It is zero unless `Γ[C]`
is connected and `τ(Γ[C]) = 0`.

If `C` contains a vertex on the defect, it is made from the polynomial `mixedPoly` of `Γ[C]`. If
not, and if `Γ[C]` is a Laman graph, it is made from the polynomial of U6 for the bulk. In both
cases the contribution of `C` to the anomaly at fixed times of the other edges is given by this
polynomial acting on the integrand of the contracted graph `Γ(C)` (`Diagram.positive_insertion`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MvPolynomial
variable {k : ℕ} (u : Fin k → Fin m × Fin (h+r))

/-- The polynomial of the set `C` of vertices, in the derivatives in the positions of all vertices
and in the shifts of the edges outside `Γ[C]`. It is the polynomial of `Γ[C]` with the substitution
of `λ+∂` for the momenta, multiplied by a sign and, if `C` contains a vertex on the defect, by a
power of `π`. -/
def cutOperator (t : ℕ) (hc : 0 < r+s) : MvPolynomial (G.InsertionVar C (h+r)) ℂ :=
  if ht : tau D G C h t r s = 0 ∧ C.Nonempty ∧ (G.induced C).Connected then
    if hd : (innerMarks D C).Nonempty then
      (insertionOrientation D G C h t r s * (vertexFactor h)⁻¹) •
        aeval (G.momentumOperator C) (mixedPoly (innerMarks D C) (G.induced C)
          (G.innerWord C u).get t ht.2.2 hd hc)
    else if (G.induced C).Laman (h+r) (t+s) then
      (insertionOrientation D G C h t r s * (-1 : ℂ)^((h+r+(t+s))*(C.card-1))) •
        G.insertionPoly C (t+s) u
    else 0
  else 0

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

/-- **The contribution of a proper set of vertices** with connected induced graph, at fixed positive
times of the other edges, is the value of the functional `fibreDual` of the contracted graph at the
polynomial `cutOperator`. -/
theorem positive_insertion (hc : 0 < r+s) (hb : B ∈ d.cuts)
    (τ : ↥(d.G.edgeSet B)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    d.insertion B τ = fibreDual d.D d.G B d.q d.a (outerTimes d.G B τ)
      (cutOperator d.D d.G B d.q t hc) := by
  obtain ⟨hp,hg⟩ := d.mem_cuts.mp hb
  by_cases ht : tau d.D d.G B h t r s = 0 ∧ B.Nonempty
  case neg =>
    rw [insertion,dite_eq_right (fun h => ht ⟨h.1,h.2.1⟩),
      cutOperator,dite_eq_right (fun h => ht ⟨h.1,h.2.1⟩),map_zero]
  rw [cutOperator,dite_eq_left ⟨ht.1,ht.2,hg⟩]
  by_cases hd : (innerMarks d.D B).Nonempty
  · obtain ⟨v,hv⟩ := hd
    rw [dite_eq_left (show (innerMarks d.D B).Nonempty from ⟨v,hv⟩),map_smul,smul_eq_mul,
      d.quotient_marked B hc ht.1 hg hv τ hτ]
    exact congrArg (_ * ·) (chart_action d.D d.G B d.q d.a τ _ _
      (markedChart_volume d.D B ⟨v,hv⟩) (markedChart_eq d.D B hv)
      d.connected d.marked hc ht.2 hp d.test hτ _)
  · rw [dite_eq_right hd]
    have he := Finset.not_nonempty_iff_eq_empty.mp hd
    obtain ⟨A,ho⟩ : ∃ A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s)),
        ∀ z, A.e z = z := by
      rw [he]
      obtain ⟨v⟩ := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr ht.2)
      obtain ⟨A,_,ho⟩ := bulkOrbit_exists (h := h) (t := t) (r := r) (s := s) v
      exact ⟨A,ho⟩
    rw [d.quotient_bulk B hc ht.1 hg he A ho τ hτ,
      chart_action d.D d.G B d.q d.a τ A _ (bulkChart_volume d.D B he)
        (bulkChart_eq d.D B he A ho) d.connected d.marked hc ht.2 hp d.test hτ]
    split <;> simp

end Diagram

end HTProof.Graph.Defect
end

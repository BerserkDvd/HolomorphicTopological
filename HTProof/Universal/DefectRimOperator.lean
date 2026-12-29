module

public import HTProof.Universal.DefectCutOperator
public import HTProof.Universal.DefectRimChart

/-!
# The contribution of a set of vertices as one polynomial, with a marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let `B` be a nonempty proper set
of vertices of a graph `Γ`, such that `Γ[B]` is connected and `τ(Γ[B]) = 0`. The polynomial
`cutOperator` combines the two cases, that `B` contains a vertex on the defect and that it does not.
It is the polynomial of `Γ[B]` with the substitution `momentumOperator`, including the constant
factors. By `positive_insertion` the contribution `insertion` of `B`, that is, the limit for small
Schwinger times of the edges in `B`, is the value of the functional `fibreDual` of the contracted
graph on this polynomial, at all positive times of the other edges. The differential of the time of
an edge `j` which does not have both ends in `B` is inserted on both sides.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open MvPolynomial
variable {h t r s : ℕ} (d : Diagram h t r s) (B : Finset (Fin d.n))
  (j : Fin (d.G.edgeSet B)ᶜ.card)

/-- **The contribution of a set `B` of vertices**, with a marked edge `j` outside it, is the
integral over the positions of the contracted graph for the polynomial `cutOperator`, at all
positive times of the edges outside the set. The set is nonempty and proper, its induced graph is
connected, and `τ(Γ[B]) = 0`. -/
theorem positive_insertion (hT : tau d.D d.G B h t r s = 0 ∧ B.Nonempty) (hc : 0 < r+s) (hb : B ∈ d.cuts)
    (τ : ↥(d.G.edgeSet B)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    insertion d (d.G.outerEdge B j).val B τ = fibreDual d.D d.G B j d.q d.a (outerTimes d.G B τ)
      (cutOperator d.D d.G B d.q t hc) := by
  obtain ⟨hp,hg⟩ := d.mem_cuts.mp hb
  have ht := hT
  rw [cutOperator,dite_eq_left ⟨ht.1,ht.2,hg⟩]
  by_cases hd : (innerMarks d.D B).Nonempty
  · obtain ⟨v,hv⟩ := hd
    rw [dite_eq_left (show (innerMarks d.D B).Nonempty from ⟨v,hv⟩),map_smul,smul_eq_mul,
      quotient_marked d B j hc ht.1 hg hv τ hτ]
    exact congrArg (_ * ·) (chart_action d.D d.G B j d.q d.a τ _ _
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
    rw [quotient_bulk d B j hc ht.1 hg he A ho τ hτ,
      chart_action d.D d.G B j d.q d.a τ A _ (bulkChart_volume d.D B he)
        (bulkChart_eq d.D B he A ho) d.connected d.marked hc ht.2 hp d.test hτ]
    split <;> simp


end HTProof.Graph.Defect.Rim
end

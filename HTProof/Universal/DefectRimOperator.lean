module

public import HTProof.Universal.DefectRimChart

/-!
# The inner collision as the cut polynomial

Section 7, U7. This identification holds at arbitrary positive exterior
times. Only the location of the upper mark is specified.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
open MvPolynomial
variable {h t r s : ℕ} (d : Diagram h t r s) (B : Finset (Fin d.n))
  (j : Fin (d.G.edgeSet B)ᶜ.card)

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

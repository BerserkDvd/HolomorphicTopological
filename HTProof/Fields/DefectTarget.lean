module

public import HTProof.Fields.DefectLastEval

/-!
# Degree and order of the defect Maurer–Cartan operator

Section 7, F2 and D3. A nonzero mixed collision has a surviving
word of the opposite total parity to the defect interaction.
Packing the normal multi-indices into its labels preserves this
parity. The contribution of arity n lies in the n-th ideal power.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented

open Operator Koszul Graph TensorProduct MvPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {h t r s n l : ℕ}
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hc : 0 < r+s)

theorem pack_mem (G : PairingData ι (h+r) (t+s)) (P : Parameters R) (I : Ideal R)
    (a : Fin l → ι) (hl : 0 < l) (U : Jets (Fin l) (h+r)) (z : R) (j : ℕ)
    (hz : z ∈ I) (he : P.parity z = (-1 : ℂ)^j • z)
    (hd : (-1 : ℂ)^((oddPlaces G.odd a).card + j) = (-1 : ℂ)^(h+t+1)) :
    Marked.pack G.odd h t r a hl U ⊗ₜ[ℂ] z ∈
      couplings P.parity (labels G.odd h t r).odd h I (h+t+1) := by
  induction U using MvPolynomial.induction_on' with
  | add U V hu hv =>
    rw [map_add,TensorProduct.add_tmul]
    exact Submodule.add_mem _ hu hv
  | monomial d c =>
    erw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,Marked.pack_monomial G a hl d,← TensorProduct.smul_tmul']
    apply Submodule.smul_mem
    exact (labels G.odd h t r).class_mem P.parity I (packed a hl d).label
      (jetClass _ _ (tensorJets (packed a hl d).jet)) z _ j hz he hd

theorem inner_mem (y : Fin (n+2) → B.Index ⊕ Y.Index) :
    faceSign (marked y) h t r s • etaTuple hc B Y y ∈
      couplings P.parity (labels G.odd h t r).odd h (P.ideal^(n+2)) (h+t+1) := by
  have hv (i) : coefficients B Y y i ∈ P.ideal := by
    simp only [coefficients,Function.comp_apply]
    cases y i with
    | inl j => exact B.mem j
    | inr j => exact Y.mem j
  have ht (i) : P.parity (coefficients B Y y i) =
      (-1 : ℂ)^parities B Y y i • coefficients B Y y i := by
    simp only [coefficients,parities,Function.comp_apply]
    cases y i with
    | inl j => exact B.homogeneous j
    | inr j => exact Y.homogeneous j
  by_cases he : (marked y).Nonempty
  · rw [etaTuple,dite_eq_left he,Finset.smul_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [← Marked.output_eta G (marked y) hc (words B Y y) (parities B Y y)
      (coefficients B Y y) P.hbar he (Nat.succ_pos n) q]
    split
    · rename_i hf
      by_cases hz : Marked.output G (marked y) hc (JetWord.labels (words B Y y)) q
          (tensorJets (JetWord.jets (words B Y y))) = 0
      · simp [hz]; exact Submodule.zero_mem _
      refine pack_mem G P _ _ hf _ _ (∑ i, parities B Y y i) ?_ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (collect_mem _ _ _ hv)
      · rw [PairingData.matchWeight,map_mul,map_pow,P.even,reflect_collect _ _ _ _ ht,
          mul_smul_comm]
      · have hp := Marked.output_degree G (marked y) hc (JetWord.labels (words B Y y))
          (parities B Y y) q _ (by rw [JetWord.count_owner]; exact tuple_profile B Y y) hz
        simpa only [rootDegree,Finset.univ_inter,ite_eq_left he,add_zero] using hp
    · exact Submodule.zero_mem _
  · simp [etaTuple,he]; exact Submodule.zero_mem _

theorem eta_quadratic :
    eta B Y hc ∈ couplings P.parity (labels G.odd h t r).odd h (P.ideal^2) (h+t+1) := by
  rw [eta]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (couplings_mono _ _ _ _ (Ideal.pow_le_pow_right (Nat.le_add_left 2 k))
      (Submodule.sum_mem _ fun y _ => inner_mem B Y hc y))

end HTProof.Pairing.Defect.Oriented
end

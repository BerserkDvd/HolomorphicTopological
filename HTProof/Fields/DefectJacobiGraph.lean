module

public import HTProof.Fields.DefectJacobiSymbol

/-!
# Mixed graph Jacobi in the tangential quotient

Section 7, U7. Every nonzero double insertion has excess one. Its sum
therefore vanishes on every test by the upper surface identity.
Testing normal monomials separately detects exactly the tangent ideal.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
open Pairing.Defect.Momentum
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (A : Graph n m)
  (B : Finset (Fin n)) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r))

def nested (t : ℕ) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r)) :=
  (-1 : ℂ)^Rim.degree D B h t r s •
    compose D A B t hc q (cutOperator D A B q t hc)

theorem nested_zero (he : Graph.Defect.tau D A Finset.univ h t r s ≠ 1) :
    nested D A B t hc q = 0 := by
  by_cases ht : Graph.Defect.tau D A B h t r s = 0
  case neg =>
    rw [nested,cutOperator,dite_eq_right (fun h => ht h.1),map_zero,smul_zero]
  have hout : Graph.Defect.tau (outerMarks D B) (A.contract B) Finset.univ h t r s ≠ 0 := by
    rw [contract_tau (Finset.mem_univ _),show Graph.expand B Finset.univ = Finset.univ by
      ext; simp,ht]
    omega
  have hz (P : MvPolynomial (A.InsertionVar B (h+r)) ℂ) :
      compose D A B t hc q P = 0 := by
    induction P using MvPolynomial.induction_on' with
    | add P Q hp hq => rw [map_add,hp,hq,add_zero]
    | monomial d c =>
      rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
        map_smul,← variablesOf_list,compose_word,symbol_zero _ _ hc _ hout,map_zero,mul_zero,
        smul_zero]
  rw [nested,hz,smul_zero]

theorem paired_limit (d : Diagram h t r s) (C : Finset (Fin d.n)) (hp : C ≠ Finset.univ) :
    Tendsto (d.paired hc C) (𝓝[>] 0)
      (𝓝 (vertexFactor h * Graph.Defect.action (⟨d.a,d.test⟩ : Probe d.n h t r s)
        (nested d.D d.G C t hc d.q))) := by
  by_cases hn : C.Nonempty
  · have hl := compose_limit d.D d.G C hc d.q d.connected d.marked hn hp
      (⟨d.a,d.test⟩ : Probe d.n h t r s) (cutOperator d.D d.G C d.q t hc)
    rw [nested,map_smul,smul_eq_mul,mul_left_comm (vertexFactor h)]
    exact hl.const_mul _
  · have hz : cutOperator d.D d.G C d.q t hc = 0 := dite_eq_right fun h => hn h.2.1
    unfold Diagram.paired
    simp [nested,hz]

theorem jacobi_test (A : Graph n (m+1)) (hg : A.Connected) (hd : D.Nonempty)
    (q : Fin k → Fin (m+1) × Fin (h+r)) (a : Probe n h t r s) :
    Graph.Defect.action a (∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)),
      nested D A C t hc q) = 0 := by
  by_cases he : Graph.Defect.tau D A Finset.univ h t r s = 1
  case neg => simp [fun C => nested_zero D A C hc q he]
  let d : Diagram h t r s := ⟨n,m,k,D,hd,A,hg,a.a,a.test,q⟩
  let d' := d.retest ⟨_,a.test.d⟩
  have hz : ¬d'.Tight := fun h => (show (1 : ℤ) ≠ 0 by decide) (he.symm.trans h.1)
  have hlim := surface_limit d' hc
  rw [d'.collision_zero hc hz] at hlim
  have hsum := tendsto_finsetSum (Finset.univ.erase (Finset.univ : Finset (Fin n)))
    (fun C hC => paired_limit hc d C (Finset.mem_erase.mp hC).1)
  apply mul_left_cancel₀ (vertexFactor_ne h)
  rw [mul_zero,map_sum,Finset.mul_sum]
  exact tendsto_nhds_unique hsum (hlim.congr'
    (eventually_nhdsWithin_of_forall fun L hL => d.surface_cuts hc hL))

theorem mixed_u7 (A : Graph n (m+1)) (hg : A.Connected) (hd : D.Nonempty)
    (q : Fin k → Fin (m+1) × Fin (h+r)) :
    (∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin n)), nested D A C t hc q) ∈
      ideal n r (0 : Lambda.Mom h) := by
  exact action_kernel hd.choose _ (jacobi_test D hc A hg hd q)

end HTProof.Pairing.Marked
end

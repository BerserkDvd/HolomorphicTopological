module

public import HTProof.Fields.DefectLambdaIdeal
public import HTProof.Fields.DefectLambdaTerms

/-!
# Packing commutes with shifted tangential differentiation

Section 7, F1. After packing normal indices as labels,
the graph ideal maps into the shifted operator relations.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

variable (odd : ι → Bool) (a : Fin l → ι) (hl : 0 < l)
  (d : Fin l × Fin (h+r) →₀ ℕ)

theorem pack_one (t : ℕ) :
    packOp odd h t r a hl (monomial d 1) =
      remove (jetOdd odd r) h (((Defect.labels odd h t r).fields.letters
        (jetLabels a (normalIndex d))).realize (monomial (tangentIndex d) 1)) := by
  have he : packOp odd h t r a hl (monomial d 1) =
      remove (jetOdd odd r) h
        (((Defect.labels odd h t r).fields.letters (packed a hl d).label).realize
          (tensorJets (packed a hl d).jet)) :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [he,← tensor_separate]
  rfl

theorem pack_X (t : ℕ) (i : Fin l) (j : Fin h) :
    packOp odd h t r a hl (X (i,Fin.castAdd r j) * monomial d 1) =
      remove (jetOdd odd r) h (((Defect.labels odd h t r).fields.letters
        (jetLabels a (normalIndex d))).realize (X (i,j) * monomial (tangentIndex d) 1)) := by
  let e := Finsupp.single (i,Fin.castAdd r j) (1 : ℕ)
  have he : normalIndex (e+d) = normalIndex d := by
    funext b q
    have hn : Fin.castAdd r j ≠ Fin.natAdd h q := by
      intro h'
      have hx : j.val = h+q.val := congrArg Fin.val h'
      omega
    simp [normalIndex,e,hn]
  have ht : tangentIndex (e+d) = Finsupp.single (i,j) 1 + tangentIndex d := by
    ext ⟨b,q⟩
    simp [tangentIndex,e,Finsupp.single_apply]
  erw [MvPolynomial.X,MvPolynomial.X,monomial_mul_monomial,monomial_mul_monomial,one_mul,pack_one,he,ht]

theorem pack_total (t : ℕ) (P : Jets (Fin l) (h+r)) (j : Fin h) :
    packOp odd h t r a hl (total (Fin.castAdd r j) * P) =
      partialOp (jetOdd odd r) j (packOp odd h t r a hl P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,hp,hq,map_add,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      mul_smul_comm,map_smul,map_smul,map_smul,pack_one,total,Finset.sum_mul,map_sum]
    simp only [pack_X]
    erw [← map_sum,← map_sum,← Finset.sum_mul,← remove_derivative,← Letters.realize_total]
    rfl

theorem pack_mem (t : ℕ) (ν : Lambda.Mom h) {P : Jets (Fin l) (h+r)}
    (hp : P ∈ ideal l r ν) :
    packOp odd h t r a hl P ∈ Lambda.opTotals (jetOdd odd r) ν := by
  suffices ∀ Q, packOp odd h t r a hl (P * Q) ∈ Lambda.opTotals (jetOdd odd r) ν by
    simpa using this 1
  change P ∈ Submodule.span (Jets (Fin l) (h+r)) (Set.range (gen r ν)) at hp
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨j,rfl⟩ := hp
    intro Q
    rw [gen,add_mul,← MvPolynomial.smul_eq_C_mul,map_add,map_smul,pack_total]
    exact Submodule.mem_iSup_of_mem j (show _ ∈ LinearMap.range (Lambda.opD (jetOdd odd r) ν j)
      from ⟨_,rfl⟩)
  | zero => intro Q; simp
  | add P Q _ _ hp hq =>
    intro U
    rw [add_mul,map_add]
    exact Submodule.add_mem _ (hp U) (hq U)
  | smul c P _ hp =>
    intro Q
    rw [smul_eq_mul,mul_comm c,mul_assoc]
    exact hp _

end HTProof.Pairing.Defect.Momentum
end

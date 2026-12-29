module

public import HTProof.Fields.IntrinsicLambdaWord
public import HTProof.Fields.DefectLambdaSource

/-!
# Total derivatives of local operators on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The map `packOp` of `IntrinsicLambdaSymbol.lean`
turns a polynomial in the derivatives of the letters `a` into a local operator on the defect.

* `normalPart` is this map for fixed normal derivatives of the letters, on the polynomials in the
  derivatives along the defect. It is zero if a field of the defect has a normal derivative. This
  condition does not concern the derivatives along the defect.
* `pack_total`: so the multiplication of the polynomial by the sum of the derivatives of all letters
  in a direction along the defect becomes the total derivative of the local operator in this
  direction.
* `pack_mem`: for each direction `i` along the defect there is the element which is the sum of the
  derivatives of all letters in this direction, plus the number `ν_i`. The ideal of these elements
  is mapped to sums of elements `(∂_i + ν_i) O`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
variable (odd : ι → Bool) (A : PairingData κ h t) (a : Fin k → ι ⊕ κ) (hk : 0 < k)
  (d : Fin k × Fin (h+r) →₀ ℕ)

/-- The local operator on the defect for the letters `a` with the normal derivatives `b`, as a
linear function of the polynomial in their derivatives along the defect. It is zero if a field of
the defect has a normal derivative. -/
def normalPart (b : Fin k → Fin r → ℕ) :
    Jets (Fin k) h →ₗ[ℂ] Op (theory odd A r).odd h :=
  if ∀ i, asJet (project (a i,b i)) = (a i,b i) then
    (vertexFactor h)⁻¹ • ((remove (theory odd A r).odd h).comp
      ((theory odd A r).fields.letters (project ∘ jetLabels a b)).realize)
  else 0

/-- The value of `packOp` on a monomial `d`: its normal derivatives become part of the labels of the
letters. -/
theorem pack_one :
    packOp odd A a hk r (monomial d 1) =
      normalPart odd A a (normalIndex d) (monomial (tangentIndex d) 1) := by
  have he : packOp odd A a hk r (monomial d 1) =
      let v := packed a hk d
      if ∀ i, asJet (project (v.label i)) = v.label i then
        (vertexFactor h)⁻¹ • remove (theory odd A r).odd h
          (((theory odd A r).fields.letters (project ∘ v.label)).realize (tensorJets v.jet))
      else 0 := Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [he,normalPart,← tensor_separate]
  dsimp only [packed,jetLabels]
  split_ifs with h₁
  · erw [ite_eq_left h₁]
    rfl
  · erw [ite_eq_right h₁]
    rfl

/-- The value of `packOp` on a monomial with one more derivative along the defect. -/
theorem pack_X (i : Fin k) (j : Fin h) :
    packOp odd A a hk r (MvPolynomial.X (i,Fin.castAdd r j) * monomial d 1) =
      normalPart odd A a (normalIndex d) (MvPolynomial.X (i,j) * monomial (tangentIndex d) 1) := by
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

/-- For fixed normal derivatives of the letters: if the polynomial is multiplied by the sum of the
derivatives of all letters in the direction `j` along the defect, the local operator is
differentiated in this direction. -/
theorem normal_total (b : Fin k → Fin r → ℕ) (P : Jets (Fin k) h) (j : Fin h) :
    normalPart odd A a b (total j * P) =
      partialOp (theory odd A r).odd j (normalPart odd A a b P) := by
  rw [normalPart]
  split
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,map_smul]
    erw [← remove_derivative,← Letters.realize_total]
  · simp

/-- **The sum of the derivatives of all letters** in the direction `j` along the defect is the total
derivative: if the polynomial `P` is multiplied by it, the local operator is differentiated in the
direction `j`. -/
theorem pack_total (P : Jets (Fin k) (h+r)) (j : Fin h) :
    packOp odd A a hk r (total (Fin.castAdd r j) * P) =
      partialOp (theory odd A r).odd j (packOp odd A a hk r P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,hp,hq,map_add,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      mul_smul_comm,map_smul,map_smul,map_smul,pack_one,total,Finset.sum_mul,map_sum]
    simp only [pack_X]
    rw [← map_sum,← Finset.sum_mul]
    exact congrArg (c • ·) (normal_total odd A a (normalIndex d) _ j)

/-- **The ideal of the total derivatives, shifted by the momentum `ν`,** is mapped to the local
operators which are zero in the classes with the momentum `ν`. -/
theorem pack_mem (ν : Lambda.Mom h) {P : Jets (Fin k) (h+r)}
    (hp : P ∈ ideal k r ν) :
    packOp odd A a hk r P ∈ Lambda.opTotals (theory odd A r).odd ν := by
  suffices ∀ Q, packOp odd A a hk r (P * Q) ∈ Lambda.opTotals (theory odd A r).odd ν by
    simpa using this 1
  change P ∈ Submodule.span (Jets (Fin k) (h+r)) (Set.range (gen r ν)) at hp
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨j,rfl⟩ := hp
    intro Q
    rw [gen,add_mul,← MvPolynomial.smul_eq_C_mul,map_add,map_smul,pack_total]
    exact Submodule.mem_iSup_of_mem j (show _ ∈ LinearMap.range (Lambda.opD (theory odd A r).odd ν j)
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

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.DefectLambdaFree
public import HTProof.Fields.IntrinsicLambdaPack

/-!
# A permutation of the letters of a local operator on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. `pack_move`: if the letters `a` and the variables
of the polynomial in their derivatives are permuted together, the local operator `packOp` on the
defect is multiplied by the Koszul sign of the permutation of the odd letters. The condition that
the fields of the defect have no normal derivatives does not depend on the order of the letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

variable (odd : ι → Bool) (A : PairingData κ h t) (a : Fin k → ι ⊕ κ) (hk : 0 < k)

/-- **A permutation `τ` of the letters multiplies the local operator by its Koszul sign.** -/
theorem pack_move (τ : Equiv.Perm (Fin k)) (P : Jets (Fin k) (h+r)) :
    packOp odd A (a ∘ τ.symm) hk r (rename (Prod.map τ id) P) =
      letterSign (oddPlaces (Sum.elim odd A.odd) a) τ • packOp odd A a hk r P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,smul_add]
  | monomial d c =>
    let e := d.mapDomain (Prod.map τ id)
    let b := jetLabels a (normalIndex d)
    let b' := jetLabels (a ∘ τ.symm) (normalIndex e)
    let F := theory odd A r
    have he : tangentIndex e = (tangentIndex d).mapDomain (Prod.map τ id) := by
      ext ⟨i,j⟩
      obtain ⟨p,rfl⟩ := τ.surjective i
      rw [Defect.Momentum.index_move]
      exact Defect.Momentum.index_move τ d p _
    have ha (i) : b' (τ i) = b i := by
      simp only [b',b,jetLabels,Function.comp_apply,Equiv.symm_apply_apply,Prod.mk.injEq,true_and]
      exact funext fun j => Defect.Momentum.index_move τ d i _
    have hv : (∀ i, asJet (project (b' i)) = b' i) ↔ ∀ i, asJet (project (b i)) = b i := by
      rw [← τ.forall_congr_right]
      simp only [ha]
    have hb (i) : (F.fields.letters (project ∘ b')).jet (τ i) =
        (F.fields.letters (project ∘ b)).jet i := by
      simp only [Fields.letters,Function.comp_apply,ha]
    have hs : oddPlaces F.fields.odd (project ∘ b) = oddPlaces (Sum.elim odd A.odd) a := by
      have ho : F.fields.odd ∘ (project ∘ b) = Sum.elim odd A.odd ∘ a := by
        funext i
        change (theory odd A r).odd (project (a i, normalIndex d i)) = Sum.elim odd A.odd (a i)
        cases a i <;> rfl
      exact congrArg (fun u : Fin k → Bool => Finset.univ.filter fun i => u i = true) ho
    have hm := Letters.realize_move (F.fields.super_letters (project ∘ b)) τ hb
      (monomial (tangentIndex d) 1)
    rw [rename_monomial,← he,hs] at hm
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,smul_comm (letterSign _ _),rename_monomial,pack_one,pack_one]
    rw [normalPart,normalPart]
    by_cases hv' : ∀ i, asJet (project (b i)) = b i
    · erw [ite_eq_left (hv.mpr hv'),ite_eq_left hv',LinearMap.smul_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,LinearMap.comp_apply,hm,map_smul,smul_comm (vertexFactor h)⁻¹]
      rfl
    · erw [ite_eq_right (mt hv.mp hv'),ite_eq_right hv']
      simp

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

module

public import HTProof.Fields.FiniteVariation
public import HTProof.Fields.OddParameters

/-!
# Shifting a coupling by an odd parameter

Layer F, for statement D1 of `SPEC.md`. Let `g` be a coupling and `ξ` an interaction of the opposite
total parity, with coefficients which need not be in the ideal of the parameters. Then `g + θ ξ` is
a coupling over the parameters with a new odd parameter `θ` (`PairingData.shiftCoupling`). In `θ ξ`
the parameter is moved past the fields, which gives a sign for every word (`PairingData.moveTheta`,
`PairingData.extendCoeff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul TensorProduct JetWord OddExtension
open scoped Classical

variable {R ι β γ : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (P : Parameters R)

/-- The map `ξ ↦ θ ξ`, where `θ` is moved past the fields to the coefficients. -/
def moveTheta : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] Ext P.parity :=
  TensorProduct.map (reflectIn G.odd H)
    ((LinearMap.mulLeft ℂ (gen P.parity)).comp (base P.parity).toLinearMap)

variable (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)

/-- The coefficients of the words of `g + θ ξ`. -/
def extendCoeff : β ⊕ γ → Ext P.parity :=
  Sum.elim (base P.parity ∘ c)
    (fun j => (-1 : ℂ)^degree G.odd (Y j) • (gen P.parity * base P.parity (r j)))

theorem extendCoeff_val :
    (OddExtension.algebra P.parity).val ∘ G.extendCoeff P c Y r =
      G.shiftedCoeff P.parity X c Y r := by
  funext i
  cases i <;> rfl

/-- The coefficients of the words of `θ ξ` are in the ideal. -/
theorem extendCoeff_marked (j : γ) : G.extendCoeff P c Y r (.inr j) ∈ P.extend.ideal := by
  change body P.parity (G.extendCoeff P c Y r (.inr j)) ∈ P.ideal
  rw [extendCoeff,Sum.elim_inr,map_smul,body_mul,← pair_gen,body_pair,zero_mul,smul_zero]
  exact zero_mem _

theorem extendCoeff_mem (hc : ∀ i, c i ∈ P.ideal) (i : β ⊕ γ) :
    G.extendCoeff P c Y r i ∈ P.extend.ideal := by
  cases i with
  | inl j =>
    change body P.parity (base P.parity (c j)) ∈ P.ideal
    rw [body_base]
    exact hc j
  | inr j => exact G.extendCoeff_marked P c Y r j

/-- The coefficient of `θ` in the coefficient of a word of `θ ξ`. -/
theorem coeff_extendCoeff (j : γ) : coeff P.parity (G.extendCoeff P c Y r (.inr j)) =
    (-1 : ℂ)^degree G.odd (Y j) • P.parity (r j) := by
  rw [extendCoeff,Sum.elim_inr,map_smul,coeff_mul,coeff_base,body_base,← pair_gen,coeff_pair,
    mul_zero,zero_add,one_mul]

/-- The parities of these coefficients. -/
theorem extendCoeff_eigen (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
    (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j) (i : β ⊕ γ) :
    P.extend.parity (G.extendCoeff P c Y r i) =
      (-1 : ℂ)^shiftedDegree v u i • G.extendCoeff P c Y r i := by
  change OddExtension.parity P.parity _ = _
  cases i with
  | inl j =>
    rw [extendCoeff,Sum.elim_inl,Function.comp_apply,parity_base,ht,map_smul]
    rfl
  | inr j =>
    rw [extendCoeff,Sum.elim_inr,map_smul,map_mul,parity_gen,parity_base,hs,map_smul]
    erw [neg_mul (gen P.parity),mul_smul_comm ((-1 : ℂ)^u j),shiftedDegree,
      Sum.elim_inr,pow_succ,mul_neg_one,neg_smul,smul_neg,smul_comm]

/-- The total parity of the words of `g + θ ξ` is that of `g`. -/
theorem shift_parity
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
    (i : β ⊕ γ) :
    (-1 : ℂ)^(degree G.odd (Sum.elim X Y i) + shiftedDegree v u i) = (-1 : ℂ)^(H+T) := by
  cases i with
  | inl j => exact hp j
  | inr j =>
    rw [Sum.elim_inr,shiftedDegree,Sum.elim_inr,← add_assoc,pow_succ,hq,pow_succ,
      mul_assoc,neg_mul_neg,one_mul,mul_one]

variable [Fintype β] [Fintype γ]

/-- The sum of these words is `g + θ ξ`. -/
theorem present_extend :
    G.present (Sum.elim X Y) (G.extendCoeff P c Y r) =
      (base P.parity).toLinearMap.lTensor _ (G.present X c) + G.moveTheta P (G.present Y r) := by
  rw [present,Fintype.sum_sum_type,present,present,map_sum,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moveTheta,TensorProduct.map_tmul,reflect_class,TensorProduct.smul_tmul]
  rfl

/-- **The coupling `g + θ ξ`** over the parameters with a new odd parameter `θ`. -/
def shiftCoupling (g : G.SpaceAt P (H+T)) (z : G.SpaceAt P (H+T+1)) :
    G.SpaceAt P.extend (H+T) :=
  ⟨(base P.parity).toLinearMap.lTensor _ g.val + G.moveTheta P z.val,by
    obtain ⟨β,_,X,v,c,hp,hc,ht,hg⟩ :=
      G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
    obtain ⟨γ,_,Y,u,r,hq,_,hs,hz⟩ :=
      G.coupling_presentation P.parity P.ideal _ P.invol P.stable z.prop
    rw [← hg,← hz,← present_extend]
    exact G.present_mem _ (shiftedDegree v u) _ _ _ (G.shift_parity X v Y u hp hq)
      (G.extendCoeff_mem P c Y r hc) (G.extendCoeff_eigen P v c Y u r ht hs)⟩

end HTProof.Pairing.Operator.PairingData
end

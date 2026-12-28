module

public import HTProof.Fields.FreshDirections

/-!
# The differential on interactions

Layer D, D5. The linear part of eta at a zero is a differential on
`In ⊗ R`, the interactions with coefficients. An interaction in its
kernel is a deformation of the theory to first order. This is not the
BRST differential on local operators, because total derivatives and
constants are zero in `In`.

Conjugate the two parity components by the fresh direction
equivalence. On a homogeneous class we recover the linear part by
marking on the right once or twice, according to the parity of the
class.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

open OddExtension

namespace Operator.PairingData

open JetWord

variable {ι β : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)


open Infinitesimals

variable (g : G.SpaceAt P (H+T))

/-- **The differential on interactions**, the linear part of eta at `g` on elements of both parities
(`eta_oddPerturb`, `eta_dualPerturb`). -/
def differential : Module.End ℂ (In G.odd H ⊗[ℂ] R) :=
  let E := G.freshEquiv P (H+T)
  E.symm.toLinearMap.comp
    ((G.tangentDifferential hd hG (G.over g) (fresh P)).comp E.toLinearMap)

theorem differential_sq (hg : G.eta hd hG P g = 0) :
    (G.differential hd hG g)^2 = 0 := by
  let E := G.freshEquiv P (H+T)
  let D := G.tangentDifferential hd hG (G.over g) (fresh P)
  have h : D^2 = 0 := G.tangentDifferential_sq hd hG _ _ (by rw [eta_over,hg,over_zero])
  rw [sq]
  apply LinearMap.ext
  intro x
  change E.symm (D (E (E.symm (D (E x))))) = 0
  rw [E.apply_symm_apply,← Module.End.mul_apply,← sq,h,LinearMap.zero_apply,map_zero]

/-- `h` has total parity `d`, of the letters and the coefficients together. -/
def homogeneous (P : Parameters R) (d : ℕ) (h : In G.odd H ⊗[ℂ] R) : Prop :=
  TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap h = (-1 : ℂ)^d • h

variable {d e : ℕ} (P : Parameters R) (h : In G.odd H ⊗[ℂ] R)

def markedClass (he : -(-1 : ℂ)^d = (-1 : ℂ)^e) (hh : G.homogeneous P d h) :
    G.Direction (fresh P) e :=
  ⟨(mark P.parity).lTensor _ h,by
    refine G.transport_mem (P := P) (Q := P.extend) (d := d) (I := ⊤) (mark P.parity)
      (-1) ?_ ?_ (by rw [neg_one_mul,he]) ?_
    · intro r _
      change body P.parity (mark P.parity r) ∈ (⊥ : Ideal R)
      rw [body_mark,Ideal.mem_bot]
    · intro r
      rw [neg_one_smul]
      exact parity_mark _ _
    · rw [couplings,Submodule.mem_inf]
      refine ⟨?_,sub_eq_zero.mpr hh⟩
      clear hh
      induction h using TensorProduct.inductionOn with
      | tmul x r =>
        refine ⟨x ⊗ₜ[ℂ] (⟨r,Submodule.mem_top⟩ : (⊤ : Ideal R).restrictScalars ℂ),?_⟩
        rw [LinearMap.lTensor_tmul]
        rfl
      | add a b ha hb => exact add_mem ha hb⟩

theorem fresh_odd (hh : G.homogeneous P (H+T+1) h) :
    G.freshEquiv P (H+T) h = (G.markedClass P h (flip_prev _) hh,0) := by
  apply (G.freshEquiv P (H+T)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change h = (coeff P.parity).lTensor _ ((mark P.parity).lTensor _ h + 0)
  rw [add_zero,coeff_mark_tensor]

theorem fresh_even (hh : G.homogeneous P (H+T) h) :
    G.freshEquiv P (H+T) h = (0,G.markedClass P h (flip_next _) hh) := by
  apply (G.freshEquiv P (H+T)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change h = (coeff P.parity).lTensor _ (0 + (mark P.parity).lTensor _ h)
  rw [zero_add,coeff_mark_tensor]

theorem differential_odd (g : G.SpaceAt P (H+T)) (hh : G.homogeneous P (H+T+1) h) :
    (mark P.parity).lTensor _ (G.differential hd hG g h) =
      (G.linearPart hd hG (G.over g) (fresh P) (G.markedClass P h (flip_prev _) hh)).val := by
  rw [differential,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.coe_coe,G.fresh_odd P h hh]
  let x := G.markedClass P h (flip_prev _) hh
  change (mark P.parity).lTensor _ ((coeff P.parity).lTensor _
    ((G.oppositePart hd hG (G.over g) (fresh P) 0).val +
    (G.linearPart hd hG (G.over g) (fresh P) x).val)) = _
  rw [map_zero,Submodule.coe_zero,zero_add,fresh_split]

theorem differential_even (g : G.SpaceAt P (H+T)) (hh : G.homogeneous P (H+T) h) :
    (mark P.parity).lTensor _ (G.differential hd hG g h) =
      (G.oppositePart hd hG (G.over g) (fresh P) (G.markedClass P h (flip_next _) hh)).val := by
  rw [differential,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.coe_coe,G.fresh_even P h hh]
  let x := G.markedClass P h (flip_next _) hh
  change (mark P.parity).lTensor _ ((coeff P.parity).lTensor _
    ((G.oppositePart hd hG (G.over g) (fresh P) x).val +
    (G.linearPart hd hG (G.over g) (fresh P) 0).val)) = _
  rw [map_zero,Submodule.coe_zero,add_zero,fresh_split]

end Operator.PairingData

end HTProof.Pairing
end

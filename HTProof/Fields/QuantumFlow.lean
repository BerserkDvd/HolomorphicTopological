module

public import HTProof.Fields.QuantumOddSum
public import HTProof.Fields.TangentBase

/-!
# The flow of the odd vector field on the couplings

Layer D, for statements D1 and D5 of `SPEC.md`, section 5. Let `g` be a coupling over the parameters
`P`, and let `θ` be a new odd parameter. The flow of the vector field eta is the coupling
`g + θ η(g)` over `P.extend` (`flow`).

* The flow commutes with changes of the parameters (`flow_natural`).
* The flow does not change `g` if and only if `η(g) = 0` (`flow_eq_iff`).
* The flow with `θ` followed by the flow with a second odd parameter `θ'` is the flow with `θ + θ'`
  (`flow_twice`). The proof uses statement D1 in the form `η(g + θ η(g)) = η(g)`
  (`PairingData.eta_shift`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Quantum

open scoped Classical
set_option maxHeartbeats 1000000

open OddExtension Operator Operator.PairingData TensorProduct

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
  (P : Parameters R) (Q : Parameters V)
variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

/-- The flow `g + θ η(g)` with a new odd parameter `θ`. -/
def flow (g : G.SpaceAt P (H+T)) : G.SpaceAt P.extend (H+T) :=
  G.shiftCoupling P g (G.eta hd hG P g)

/-- The flow with `θ` on the right of the vector field: `g + (-1)^(H+T+1) η(g) θ`. -/
theorem flow_val (g : G.SpaceAt P (H+T)) :
    (flow P G hd hG g).val = (base P.parity).toLinearMap.lTensor _ g.val +
      (-1 : ℂ)^(H+T+1) • (mark P.parity).lTensor _ (G.eta hd hG P g).val := by
  simp only [flow,shiftCoupling,moveTheta_val]

/-- The coefficient of `θ` in the flow is the vector field at `g`, up to the sign `(-1)^(H+T+1)`. -/
theorem coeff_flow (g : G.SpaceAt P (H+T)) :
    (coeff P.parity).lTensor _ (flow P G hd hG g).val =
      (-1 : ℂ)^(H+T+1) • (G.eta hd hG P g).val := by
  rw [flow_val, map_add, coeff_base_tensor, zero_add, map_smul, coeff_mark_tensor]

/-- **The flow does not change a coupling if and only if it is a zero of eta.** -/
theorem flow_eq_iff (g : G.SpaceAt P (H+T)) :
    flow P G hd hG g = transport G (inclusion P) g ↔ G.eta hd hG P g = 0 := by
  constructor
  · intro h
    have he := coeff_flow P G hd hG g
    rw [h] at he
    change (coeff P.parity).lTensor _ ((base P.parity).toLinearMap.lTensor _ g.val) = _ at he
    rw [coeff_base_tensor] at he
    exact Subtype.ext ((smul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  · intro h
    apply Subtype.ext
    rw [flow_val, h, Submodule.coe_zero, map_zero, smul_zero, add_zero]
    rfl

/-- For `θ = 0` the flow is the coupling `g`. -/
theorem forget_flow (g : G.SpaceAt P (H+T)) :
    transport G (Change.forget P) (flow P G hd hG g) = g := by
  apply Subtype.ext
  change (body P.parity).lTensor _ (flow P G hd hG g).val = _
  rw [flow_val,← map_smul,← G.over_val g,reduce_perturbation]

section Coefficients
variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The change `θ ↦ θ + θ'` does not change the elements of `M ⊗ R`. -/
theorem diagonal_base_tensor (x : M ⊗[ℂ] R) :
    (Change.diagonal P).alg.toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ x) =
    (base P.extend.parity).toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,Change.diagonal_base]
  | add _ _ ha hb => simp only [map_add,ha,hb]

/-- The change `θ ↦ θ + θ'` maps `x θ` to `x θ + x θ'`, for `x` in `M ⊗ R`. -/
theorem diagonal_mark_tensor (x : M ⊗[ℂ] R) :
    (Change.diagonal P).alg.toLinearMap.lTensor _ ((mark P.parity).lTensor _ x) =
    (base P.extend.parity).toLinearMap.lTensor _ ((mark P.parity).lTensor _ x) +
    (mark P.extend.parity).lTensor _ ((base P.parity).toLinearMap.lTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,Change.diagonal_mark,tmul_add]
  | add _ _ ha hb => simp only [map_add,ha,hb]; rw [add_add_add_comm]

variable {P Q} (f : Change P Q)

/-- The extension of a change `f` to `θ` maps `x` to `f(x)` and `x θ` to `f(x) θ`, for `x` in
`M ⊗ R`. -/
theorem prolong_tensor (x : M ⊗[ℂ] R) :
    f.prolong.alg.toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ x) =
    (base Q.parity).toLinearMap.lTensor _ (f.alg.toLinearMap.lTensor _ x) ∧
    f.prolong.alg.toLinearMap.lTensor _ ((mark P.parity).lTensor _ x) =
    (mark Q.parity).lTensor _ (f.alg.toLinearMap.lTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply]
    exact ⟨congrArg (v ⊗ₜ[ℂ] ·) (f.prolong_base r),congrArg (v ⊗ₜ[ℂ] ·) (f.prolong_mark r)⟩
  | add _ _ ha hb => simp only [map_add,ha.1,ha.2,hb.1,hb.2,and_self]

/-- The coefficient of `θ` commutes with morphisms of the parameters. -/
theorem coeff_change (x : M ⊗[ℂ] Ext P.parity) :
    f.alg.toLinearMap.lTensor M ((coeff P.parity).lTensor M x) =
      (coeff Q.parity).lTensor M (f.prolong.alg.toLinearMap.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => exact congrArg (v ⊗ₜ[ℂ] ·) (f.coeff_prolong r).symm
  | add _ _ ha hb => simp only [map_add,ha,hb]

end Coefficients

/-- The coupling `x + θ z` commutes with morphisms of the parameters. -/
theorem prolong_shift {P : Parameters R} {Q : Parameters V} (f : Change P Q)
    (x : In G.odd H ⊗[ℂ] R) (z : G.SpaceAt P (H+T+1)) :
    f.prolong.alg.toLinearMap.lTensor _
        ((base P.parity).toLinearMap.lTensor _ x + G.moveTheta P z.val) =
      (base Q.parity).toLinearMap.lTensor _ (f.alg.toLinearMap.lTensor _ x) +
        G.moveTheta Q (G.mapCoupling P Q f.alg f.ideal f.graded z).val := by
  rw [map_add,G.moveTheta_val,G.moveTheta_val,map_smul,(prolong_tensor f _).1,
    (prolong_tensor f _).2]
  rfl

/-- **The flow commutes with changes of the parameters.** -/
theorem flow_natural (f : Change P Q) (g : G.SpaceAt P (H+T)) :
    transport G f.prolong (flow P G hd hG g) = flow Q G hd hG (transport G f g) :=
  Subtype.ext ((prolong_shift G f g.val _).trans (congrArg (fun z => _ + G.moveTheta Q z.val)
    (G.eta_natural hd hG P Q f.alg f.ideal f.graded f.hbar g)))

/-- **Two flows with odd parameters `θ` and `θ'` are the flow with `θ + θ'`.** There is no term with
the product of the two parameters, because eta squares to zero. -/
theorem flow_twice (g : G.SpaceAt P (H+T)) :
    flow P.extend G hd hG (flow P G hd hG g) =
      transport G (Change.diagonal P) (flow P G hd hG g) := by
  apply Subtype.ext
  change _ = (Change.diagonal P).alg.toLinearMap.lTensor _ (flow P G hd hG g).val
  have hη : G.eta hd hG P.extend (flow P G hd hG g) = G.over (G.eta hd hG P g) :=
    G.eta_shift hd hG g
  rw [flow_val,hη,over_val,flow_val,map_add,map_add,map_smul,map_smul,diagonal_base_tensor,
    diagonal_mark_tensor,smul_add,add_assoc]

end HTProof.Pairing.Quantum
end

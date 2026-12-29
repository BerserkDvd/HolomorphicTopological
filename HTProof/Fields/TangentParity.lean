module

public import HTProof.Fields.TangentIdeal

/-!
# The parity of perturbations of first order

Layer F, for statement D5 of `SPEC.md`. A linear map of the coefficients which preserves the parity,
or changes it, maps interactions of one total parity to interactions of the same, or of the
opposite, total parity (`PairingData.transport_mem`). For a new odd parameter `θ` and perturbations
with coefficients in `J` this gives the maps `x ↦ x` (`liftDir`) and `x ↦ x θ` (`markDir`), and the
map to the coefficient of `θ` (`takeDir`).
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

variable {S : Type} [Ring S] [Algebra ℂ S] {Q : Parameters S} {d e : ℕ}

/-- A linear map of the coefficients which multiplies the parity by a sign maps interactions of one
total parity to interactions of one total parity. -/
theorem transport_mem {I : Ideal R} {K : Ideal S} (f : R →ₗ[ℂ] S) (q : ℂ)
    (hi : ∀ x ∈ I, f x ∈ K) (hf : ∀ x, Q.parity (f x) = q • f (P.parity x))
    (he : q * (-1 : ℂ)^d = (-1 : ℂ)^e)
    {x : In G.odd H ⊗[ℂ] R} (hx : x ∈ couplings P.parity G.odd H I d) :
    f.lTensor _ x ∈ couplings Q.parity G.odd H K e := by
  rw [couplings,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    sub_eq_zero,LinearMap.smul_apply,LinearMap.id_apply] at hx ⊢
  constructor
  · obtain ⟨y,hy⟩ := hx.1
    rw [← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul z r =>
      refine ⟨z ⊗ₜ[ℂ] (⟨_,hi _ r.prop⟩ : K.restrictScalars ℂ),?_⟩
      simp only [LinearMap.lTensor_tmul]
      rfl
    | add x y hx hy => rw [map_add,map_add]; exact add_mem hx hy
  · have hm (y : In G.odd H ⊗[ℂ] R) :
        TensorProduct.map (reflectIn G.odd H) Q.parity.toLinearMap (f.lTensor _ y) =
          q • f.lTensor _ (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap y) := by
      induction y using TensorProduct.inductionOn with
      | tmul z r =>
        rw [LinearMap.lTensor_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
          LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,hf,TensorProduct.tmul_smul]
        rfl
      | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,smul_add]
    rw [hm,hx.2,map_smul,smul_smul,he]

variable (J : Infinitesimals P)

/-- The map `x ↦ x` from perturbations over `R` to those over `R[θ]`. -/
def liftDir (d : ℕ) : G.Direction J d →ₗ[ℂ] G.Direction J.lift d :=
  (((base P.parity).toLinearMap.lTensor _).comp
    (couplings P.parity G.odd H J.ideal d).subtype).codRestrict _
    (fun x => G.transport_mem (P := P) (Q := P.extend) (I := J.ideal) (K := J.lift.ideal)
      (d := d) (e := d) (base P.parity).toLinearMap 1
      (fun r hr => show body _ (base P.parity r) ∈ J.ideal ∧ coeff _ (base P.parity r) ∈ J.ideal
        by rw [body_base,coeff_base]; exact ⟨hr,zero_mem _⟩)
      (fun r => by rw [one_smul]; exact parity_base P.parity r) (one_mul _) x.prop)

/-- The map `x ↦ x θ`, which changes the total parity. -/
def markDir (d e : ℕ) (he : -(-1 : ℂ)^d = (-1 : ℂ)^e) :
    G.Direction J d →ₗ[ℂ] G.Direction J.lift e :=
  (((mark P.parity).lTensor _).comp
    (couplings P.parity G.odd H J.ideal d).subtype).codRestrict _
    (fun x => G.transport_mem (P := P) (Q := P.extend) (I := J.ideal) (K := J.lift.ideal)
      (d := d) (e := e) (mark P.parity) (-1)
      (fun r hr => show body _ (mark P.parity r) ∈ J.ideal ∧ coeff _ (mark P.parity r) ∈ J.ideal
        by rw [body_mark,coeff_mark]; exact ⟨zero_mem _,hr⟩)
      (fun r => by rw [neg_one_smul]; exact parity_mark P.parity r)
      (by rw [neg_one_mul,he]) x.prop)

/-- The map to the coefficient of `θ`. -/
def takeDir (d e : ℕ) (he : -(-1 : ℂ)^d = (-1 : ℂ)^e) :
    G.Direction J.lift d →ₗ[ℂ] G.Direction J e :=
  (((coeff P.parity).lTensor _).comp
    (couplings P.extend.parity G.odd H J.lift.ideal d).subtype).codRestrict _
    (fun x => G.transport_mem (P := P.extend) (Q := P) (I := J.lift.ideal) (K := J.ideal)
      (d := d) (e := e) (coeff P.parity) (-1) (fun _ h => h.2)
      (fun r => by
        change P.parity (coeff _ r) = (-1 : ℂ) • coeff P.parity (OddExtension.parity P.parity r)
        rw [coeff_parity,neg_one_smul,neg_neg])
      (by rw [neg_one_mul,he]) x.prop)

theorem flip_next (d : ℕ) : -(-1 : ℂ)^d = (-1 : ℂ)^(d+1) := by rw [pow_succ,mul_neg_one]

theorem flip_prev (d : ℕ) : -(-1 : ℂ)^(d+1) = (-1 : ℂ)^d := by rw [← flip_next,neg_neg]

/-- The map `x ↦ x θ` is injective. -/
theorem markDir_injective (he : -(-1 : ℂ)^d = (-1 : ℂ)^e) :
    Function.Injective (G.markDir J d e he) := by
  intro x y h
  have h' := congrArg (fun z : G.Direction J.lift e => (coeff P.parity).lTensor _ z.val) h
  change (coeff _).lTensor _ ((mark _).lTensor _ x.val) =
    (coeff _).lTensor _ ((mark _).lTensor _ y.val) at h'
  exact Subtype.ext (by rwa [coeff_mark_tensor,coeff_mark_tensor] at h')

end Operator.PairingData

end HTProof.Pairing
end

module

public import HTProof.Fields.IntrinsicInputSlots
public import HTProof.Fields.IntrinsicJetWindow

/-!
# The coefficients of the words in the mixed part of the vector field

Layer F, for statement D8 of `SPEC.md`, section 7. The contribution of a choice of words to the
mixed part `mixedEta` of the vector field is a linear function `rule` of the ordered product of
their coefficients (`IntrinsicWordSum.lean`). This file computes it from the sum over the matchings
with all coefficients one.

* `rule_apply`: `rule` at the product `p b q` is the sum over the matchings with coefficients one, with
  the Koszul sign for moving the coefficients to the right of all letters, multiplied by `p b q` on
  the right.
* `rule_eq`: so `rule` is the function `JetKernel.rule` for the sum over the matchings (`letters`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Koszul TensorProduct
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}

private theorem unit_collect (f : Fin n → ℕ) :
    collect f 0 (1 : Fin n → R) Finset.univ = 1 := by
  simp [collect,indices_univ,pairs_ofFn,interchange,List.map_ofFn]
  change (List.ofFn (fun _ : Fin n => (1 : R))).prod = 1
  simp [List.ofFn_const]

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  (hc : 0 < r+s) (ℏ : R) (D : Finset (Fin (n+1)))

/-- The sum over the matchings with coefficients one is the sum of the maps `kernel` at one. -/
theorem value_eq (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) :
    (letters G A χ hc ℏ n).value D x = ∑ p, kernel G A χ hc ℏ D hd hu x p 1 := by
  change symbol G A χ hc ℏ D _ _ _ = _
  rw [symbol,dite_eq_left ⟨hd,hu⟩,LinearMap.comp_apply]
  have hw := Momentum.wick_word D hd hu hc G A χ ℏ 0 x 0 (1 : Fin (n+1) → R)
  rw [unit_collect] at hw
  rw [hw,Momentum.zero]
  exact Finset.sum_congr rfl fun p _ =>
    (kernel_collect G A χ hc ℏ D hd hu x 0 1 p).trans (by rw [unit_collect])

theorem weight_kernel (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (p : Matching (JetWord.owner x)) (a b c : R) :
    weight _ a c (kernel G A χ hc ℏ D hd hu x p 1) b =
      kernel G A χ hc ℏ D hd hu x p (a * b * c) := by
  unfold kernel
  split
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      TensorProduct.mk_apply,mul_one,map_smul,weight_tmul]
  · simp

/-- **The contribution of the words `z` depends on their coefficients only through the ordered
product.** It is the sum over the matchings with coefficients one, multiplied by this product on the
right. -/
theorem rule_apply (z : Fin (n+1) → Letter ι κ h r) (p b q : R) :
    rule G A χ hc ℏ z (p * b * q) =
      weight _ p q ((letters G A χ hc ℏ n).signedValue z) b := by
  unfold rule JetKernel.signedValue
  dsimp only
  split
  · rename_i hd
    rw [value_eq _ _ _ _ _ _ hd.1 hd.2,map_smul,map_sum,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.sum_apply]
    exact congrArg (_ • ·) (Finset.sum_congr rfl fun a _ =>
      (weight_kernel G A χ hc ℏ _ hd.1 hd.2 _ a p b q).symm)
  · rename_i hd
    have hz (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) : (letters G A χ hc ℏ n).value (marked z) x = 0 := by
      change symbol G A χ hc ℏ (marked z) _ _ _ = 0
      rw [symbol,dite_eq_right hd,LinearMap.zero_apply]
    rw [hz,smul_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]

/-- The contribution of the words `z` is the function `JetKernel.rule` for the sum over the
matchings. -/
theorem rule_eq (z : Fin (n+1) → Letter ι κ h r) :
    rule G A χ hc ℏ z = (letters G A χ hc ℏ n).rule z :=
  LinearMap.ext fun b => by
    rw [JetKernel.rule,← rule_apply,one_mul,mul_one]

end HTProof.Pairing.Defect.Intrinsic.WordSum
end

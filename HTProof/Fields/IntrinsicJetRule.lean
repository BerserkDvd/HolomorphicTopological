module

public import HTProof.Fields.IntrinsicJetWindow
public import HTProof.Fields.IntrinsicWordSum

/-!
# Reattaching the ordered coefficient to the intrinsic symbol

Compute the Wick sum once with unit coefficient and insert the entire
ordered product on the right. The loop parameter stays on the left.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Koszul TensorProduct
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n h t r s : ℕ}

def weight (V : Type) [AddCommGroup V] [Module ℂ V] (p q : R) :
    (V ⊗[ℂ] R) →ₗ[ℂ] R →ₗ[ℂ] V ⊗[ℂ] R :=
  ((LinearMap.lTensorHom V).comp ((LinearMap.mul ℂ R).flip.comp
    ((LinearMap.mulRight ℂ q).comp (LinearMap.mulLeft ℂ p)))).flip

theorem weight_tmul {V : Type} [AddCommGroup V] [Module ℂ V] (p q : R) (x : V) (a b : R) :
    weight V p q (x ⊗ₜ[ℂ] a) b = x ⊗ₜ[ℂ] (a * (p * b * q)) := rfl

private theorem unit_collect (f : Fin n → ℕ) :
    collect f 0 (1 : Fin n → R) Finset.univ = 1 := by
  simp [collect,indices_univ,pairs_ofFn,interchange,List.map_ofFn]
  change (List.ofFn (fun _ : Fin n => (1 : R))).prod = 1
  simp [List.ofFn_const]

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  (hc : 0 < r+s) (ℏ : R) (D : Finset (Fin (n+1)))

theorem value_eq (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) :
    value G A χ hc ℏ D x = ∑ p, kernel G A χ hc ℏ D hd hu x p 1 := by
  rw [value,symbol,dite_eq_left ⟨hd,hu⟩,LinearMap.comp_apply]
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

def phase (h t r s : ℕ) (D : Finset (Fin (n+1))) (f : Fin (n+1) → ℕ) :=
  koszulPairs (fun i j => interchange (f i + profile D h t r s i) (f j)) (indices Finset.univ)

def signedValue (z : Fin (n+1) → Letter ι κ h r) :=
  let x := flatten ∘ z
  phase h t r s (marked z) (degree (Sum.elim G.odd A.odd) ∘ x) •
    value G A χ hc ℏ (marked z) x

theorem rule_apply (z : Fin (n+1) → Letter ι κ h r) (p b q : R) :
    rule G A χ hc ℏ z (p * b * q) =
      weight _ p q (signedValue G A χ hc ℏ z) b := by
  unfold rule signedValue
  dsimp only
  split
  · rename_i hd
    rw [value_eq _ _ _ _ _ _ hd.1 hd.2,map_smul,map_sum,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.sum_apply]
    exact congrArg (_ • ·) (Finset.sum_congr rfl fun a _ =>
      (weight_kernel G A χ hc ℏ _ hd.1 hd.2 _ a p b q).symm)
  · rename_i hd
    simp [value,symbol,hd]

end HTProof.Pairing.Defect.Intrinsic.WordSum
end

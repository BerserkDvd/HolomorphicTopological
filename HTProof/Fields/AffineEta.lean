module

public import HTProof.Fields.EtaOutput
public import HTProof.Fields.FiniteVariation
public import HTProof.Fields.Infinitesimals

/-!
# First-order identities in a common presentation

Layer D, D5. The only products of input coefficients in a Taylor
term are the ordered Koszul product. All remaining factors are
constant along the perturbation. Thus each coefficient, including
all loop orders, preserves affine combinations modulo a square-zero
ideal. The difference itself has coefficients in that ideal.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

namespace Operator.PairingData

open JetWord

variable {ι β : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T)
  (hG : G.fields.Compatible)

variable (J : Infinitesimals P) (r : R) (hr : ∀ z, Commute r z) (X : β → JetWord ι H)
  (v : β → ℕ) (c a b w : β → R) (hm : ∀ i, J.Affine r (c i) (a i) (b i) (w i))

include hr hm in
theorem affine_coeff (n : ℕ) (s : G.EtaIndex X n) :
    J.Affine r (G.etaCoeff P.hbar X v c n s) (G.etaCoeff P.hbar X v a n s)
      (G.etaCoeff P.hbar X v b n s) (G.etaCoeff P.hbar X v w n s) := by
  unfold etaCoeff matchCoeff matchWeight collect
  apply Infinitesimals.Affine.smul
  apply Infinitesimals.Affine.smul
  refine Infinitesimals.Affine.mul (J.const r _) ?_ hr
  apply Infinitesimals.Affine.smul
  exact Infinitesimals.Affine.prod (fun i => hm (s.2.1 i)) hr _

variable [Fintype β]

include hr hm in
theorem affine_finiteEta (n : ℕ)
    (hs : G.finiteEta hd P.hbar X v a n - G.finiteEta hd P.hbar X v c n ∈
      couplings P.parity G.odd H P.ideal (H+T+1)) :
    G.finiteEta hd P.hbar X v a n - G.finiteEta hd P.hbar X v c n ∈
      couplings P.parity G.odd H J.ideal (H+T+1) ∧
    G.finiteEta hd P.hbar X v w n = G.finiteEta hd P.hbar X v a n +
      (LinearMap.mulLeft ℂ r).lTensor _ (G.finiteEta hd P.hbar X v b n -
        G.finiteEta hd P.hbar X v c n) := by
  have h := G.affine_coeff J r hr X v c a b w hm n
  rw [← G.present_eta,← G.present_eta,← G.present_eta,← G.present_eta]
  refine ⟨?_,?_⟩
  · rw [couplings,Submodule.mem_inf]
    refine ⟨?_,?_⟩
    · rw [present,present,← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [← TensorProduct.tmul_sub]
      refine ⟨G.wordClass (G.etaWord X n s) ⊗ₜ[ℂ] (⟨_,(h s).left⟩ : J.ideal.restrictScalars ℂ),?_⟩
      rw [LinearMap.lTensor_tmul]
      rfl
    · rw [G.present_eta,G.present_eta]
      exact hs.2
  · simp only [present,← Finset.sum_sub_distrib,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(h s).value,TensorProduct.tmul_add,← TensorProduct.tmul_sub,LinearMap.lTensor_tmul]
    rfl

end Operator.PairingData

end HTProof.Pairing
end

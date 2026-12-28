module

public import HTProof.Fields.IntrinsicVertexEvaluation
public import HTProof.Fields.DefectOddInput

/-!
# Right odd coefficient of a mixed graph with a distinguished final word
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 195000
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
open HTProof.Pairing.Defect.Intrinsic.Momentum
variable {n m k h t r s l : ℕ}
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (L : ℝ) (D : Finset (Fin (n+1)))
variable {P : Parameters R}
  (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R)
open OddExtension

theorem amplitude_scalar (z : ℂ) (b : R) :
    amplitude G A φ P.hbar L D (z • b) (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x)) =
      z • amplitude G A φ P.hbar L D b (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x)) := by
  rw [amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matching_eq,matching_eq]
  split
  · rw [mul_smul_comm,TensorProduct.tmul_smul,smul_comm]
  · rw [smul_zero]

theorem extract (b : Ext P.parity) :
    (coeff P.parity).lTensor _ (amplitude G A φ P.extend.hbar L D b
      (JetWord.owner x) (JetWord.labels x) (tensorJets (jets x))) =
      amplitude G A φ P.hbar L D (coeff P.parity b) (JetWord.owner x)
        (JetWord.labels x) (tensorJets (jets x)) := by
  rw [amplitude,amplitude,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matching_eq,matching_eq]
  split
  · have he (k : ℕ) : coeff P.parity (P.extend.hbar ^ k * b) =
        P.hbar ^ k * coeff P.parity b := by
      change coeff P.parity (base P.parity P.hbar ^ k * b) = _
      rw [← map_pow,OddExtension.coeff_mul,body_base,coeff_base,zero_mul,add_zero]
    rw [map_smul,LinearMap.lTensor_tmul,he]
  · rw [map_zero]

theorem last_coefficient (D : Finset (Fin (n+1+1))) (y : JetWord (ι ⊕ κ) (h+r)) (j d : ℕ) (a : R)
    (hp : (-1 : ℂ)^(degree (Sum.elim G.odd A.odd) y + j) = (-1 : ℂ)^d)
    (ha : P.parity a = (-1 : ℂ)^j • a) (v : ℕ) :
    (coeff P.parity).lTensor _ (evaluate G A φ P.extend.hbar L D (finalWord x y)
      (finalWord u v) (finalWord (base P.parity ∘ c)
        ((-1 : ℂ)^degree (Sum.elim G.odd A.odd) y • (gen P.parity * base P.parity a)))) =
      (-1 : ℂ)^d • evaluate G A φ P.hbar L D (finalWord x y) (finalWord u j)
        (finalWord c a) := by
  rw [evaluate,evaluate,final_comp,collect_final_any,collect_final_any,
    ← collect_map,extract,map_smul,OddExtension.coeff_mul,coeff_base,zero_mul,add_zero,body_base,
    map_smul,OddExtension.coeff_mul,coeff_base,body_base,mul_zero,zero_add,← pair_gen,coeff_pair,one_mul,
    ha,smul_smul,← pow_add,hp,mul_smul_comm,smul_comm,amplitude_scalar]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

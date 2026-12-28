module

public import HTProof.Fields.ExteriorEvaluation
public import HTProof.Fields.EffectiveVariation
public import HTProof.Fields.MatchingLoops

/-!
# Connected amplitudes with one coefficient

Layer D, for D3. Factor the collected coupling out of each
connected integral. The resulting linear map also commutes with
taking the right coefficient of the odd parameter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct IntegralSum OddExtension
open scoped Classical

variable {ι J σ R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T k : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (x : Fin (k+2) → JetWord ι H) (L : ℝ)

def graphAmplitude (p : Matching (JetWord.owner x)) : R →ₗ[ℂ] Response σ R :=
  if (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd (labels x)) (G.fields.coeff (labels x)) p •
      (TensorProduct.mk ℂ (Grassmann σ) R (φ.exteriorValue (labels x ∘ freeLabel p) (freeOwner p)
        (graph p) L (arrange p (tensorJets (jets x))))).comp
        (LinearMap.mulLeft ℂ (h ^ loops (k+2) p.val.card))
  else 0

def connectedAmplitude : R →ₗ[ℂ] Response σ R :=
  ∑ p, G.graphAmplitude φ h x L p

theorem graphAmplitude_eq (t : Fin (k+2) → ℕ) (r : Fin (k+2) → R)
    (p : Matching (JetWord.owner x)) :
    value (TestIntegral.effective L) (G.connectedTerm φ h x t r p) =
      G.graphAmplitude φ h x L p (collect (degree G.odd ∘ x) t r Finset.univ) := by
  rw [connectedTerm,graphAmplitude]
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  · have hm : 0 < p.val.card := by
      have hb := edge_bound _ hp.1
      omega
    rw [dite_eq_left hp,ite_eq_left hp,map_smul,TestField.edgePolynomial_effective _ _ _ _ _ _ _ _ hm]
    rfl
  · rw [dite_eq_right hp,ite_eq_right hp,map_zero,LinearMap.zero_apply]

variable (P : Parameters R)

theorem graphAmplitude_coeff (p : Matching (JetWord.owner x)) (b : Ext P.parity) :
    (coeff P.parity).lTensor _ (G.graphAmplitude φ P.extend.hbar x L p b) =
      G.graphAmplitude φ P.hbar x L p (coeff P.parity b) := by
  rw [graphAmplitude,graphAmplitude]
  split
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,TensorProduct.mk_apply,
      LinearMap.mulLeft_apply,map_smul,LinearMap.lTensor_tmul]
    rw [show P.extend.hbar = base P.parity P.hbar from rfl,← map_pow,coeff_mul,
      coeff_base,body_base,zero_mul,add_zero]
  · rw [LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem connectedAmplitude_coeff (t : Fin (k+2) → ℕ) (r : Fin (k+2) → Ext P.parity) :
    ∑ p, (coeff P.parity).lTensor _ (value (TestIntegral.effective L)
      (G.connectedTerm φ P.extend.hbar x t r p)) =
      G.connectedAmplitude φ P.hbar x L
        (coeff P.parity (collect (degree G.odd ∘ x) t r Finset.univ)) := by
  rw [connectedAmplitude,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ => by
    rw [G.graphAmplitude_eq,G.graphAmplitude_coeff]

end HTProof.Pairing.Operator.PairingData
end

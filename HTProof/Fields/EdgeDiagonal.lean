module

public import HTProof.Fields.EdgeMonomial
public import HTProof.Fields.IntegratedJets

/-!
# The diagonal of a connected amplitude

Layer F, for D3. The whole-graph term on arbitrary jet inputs
is the integrated contraction with I, with its diagonal sign.
Both sides vanish away from the Laman locus.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open MvPolynomial Graph TensorProduct IntegralSum
open scoped Classical

variable {ι J σ R : Type} [LinearOrder σ] [Fintype J] [Fintype σ] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {k n m H T : ℕ}
  (φ : TestField odd H T σ J) (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
  (G : Graph (n+1) m) (r : R) (hk : 0 < k) (hg : G.Connected)

theorem edgeWord_diagonal (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    value TestIntegral.diagonal (φ.edgeWord a ρ r G hg hk q l) =
      diagonal (H+T) (n+1) •
        (φ.integrateJets a (applyI G T ρ (withEdges q (variablesOf l))) ⊗ₜ[ℂ] r) := by
  cases m with
  | zero => simp [edgeWord,applyI]
  | succ m =>
    rw [edgeWord,map_sum,integrateJets_apply,TensorProduct.sum_tmul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [value_single,TestIntegral.diagonal]
    by_cases hl : G.Laman H T
    · have hu := wholeTerm_jetAt (φ.separated_regular a hk j) ρ l G hl q
      rw [applyI_withEdges G hg hl,← TensorProduct.smul_tmul',smul_smul]
      exact congrArg (fun z : ℂ => z • (φ.coefficient a j ⊗ₜ[ℂ] r)) hu
    · simp [wholeTerm,hl,applyI]

theorem edgePolynomial_lift (P : EdgeJets m (Fin k) H) :
    value TestIntegral.diagonal (φ.edgePolynomial a ρ G r hk hg P) =
      diagonal (H+T) (n+1) •
        (φ.integrateJets a (linearI G T ρ (edgeLift m k H P)) ⊗ₜ[ℂ] r) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,map_add,add_tmul,smul_add]
  | monomial p c =>
    rw [edgePolynomial_monomial,map_smul,edgeWord_diagonal,
      show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,edgeLift_monomial,map_smul,map_smul,← TensorProduct.smul_tmul',smul_comm]
    rfl

theorem edgePolynomial_diagonal (P : Jets (Letter m (Fin k)) H) :
    value TestIntegral.diagonal
      (φ.edgePolynomial a ρ G r hk hg (differences m (Fin k) H P)) =
      diagonal (H+T) (n+1) • (φ.integrateJets a (applyI G T ρ P) ⊗ₜ[ℂ] r) := by
  rw [edgePolynomial_lift]
  have he : applyI G T ρ (edgeLift m k H (differences m (Fin k) H P)) = applyI G T ρ P := by
    by_cases hl : G.Laman H T
    · exact applyI_lift G hg hl ρ P
    · cases m <;> simp [applyI,hl]
  rw [← he]
  rfl

end HTProof.Pairing.TestField
end

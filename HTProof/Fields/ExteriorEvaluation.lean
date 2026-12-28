module

public import HTProof.Fields.ExteriorDifferences
public import HTProof.Fields.IntegratedJets

/-!
# Exterior evaluation on a test field

Layer F, for D3. The action of the exterior graph on the
jet polynomial retains the test parameters. The coefficient
from the connected expansion factors out of the integral.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open MvPolynomial Graph IntegralSum TensorProduct
open scoped Classical

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {H T n m k : ℕ} (φ : TestField odd H T σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (G : Graph (n+1) m) (L : ℝ)

def evaluateEdges : EdgeJets m (Fin k) H →ₗ[ℂ] Grassmann σ :=
  ∑ j : Fin k → J, (edgeValue G ρ (φ.separated a j) L).smulRight (φ.coefficient a j)

theorem evaluateEdges_apply (U : EdgeJets m (Fin k) H) :
    φ.evaluateEdges a ρ G L U =
      ∑ j : Fin k → J, edgeValue G ρ (φ.separated a j) L U • φ.coefficient a j := by
  simp [evaluateEdges,LinearMap.sum_apply]

def exteriorValue : Jets (Letter m (Fin k)) H →ₗ[ℂ] Grassmann σ :=
  (φ.evaluateEdges a ρ G L).comp (differences m (Fin k) H).toLinearMap

theorem edgePolynomial_effective (r : R) (hk : 0 < k) (hg : G.Connected)
    (hm : 0 < m) (U : EdgeJets m (Fin k) H) :
    value (TestIntegral.effective L) (φ.edgePolynomial a ρ G r hk hg U) =
      φ.evaluateEdges a ρ G L U ⊗ₜ[ℂ] r := by
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m =>
    induction U using MvPolynomial.induction_on' with
    | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,add_tmul]
    | monomial p c =>
      rw [edgePolynomial_monomial,map_smul,
        show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
        map_smul,← TensorProduct.smul_tmul',evaluateEdges_apply,TensorProduct.sum_tmul]
      simp only [edgeWord,map_sum,value_single,TestIntegral.effective,edgeValue_monomial,
        ← TensorProduct.smul_tmul']
      rfl

theorem exterior_cast {m' k' : ℕ} (b : Fin k' → ι) (τ : Fin k' → Fin (n+1))
    (F : Graph (n+1) m') (e : m = m') (f : k = k')
    (hs : ∀ i, F.src (Fin.cast e i) = G.src i)
    (ht : ∀ i, F.tgt (Fin.cast e i) = G.tgt i)
    (hb : ∀ i, b (Fin.cast f i) = a i) (hτ : ∀ i, τ (Fin.cast f i) = ρ i)
    (U : Jets (Letter m (Fin k)) H) :
    φ.exteriorValue b τ F L (rename (Prod.map (along e (Fin.cast f)) id) U) =
      φ.exteriorValue a ρ G L U := by
  subst k' m'
  have he : F = G := by
    cases F
    cases G
    congr <;> exact funext (by assumption)
  have h₁ : b = a := funext hb
  have h₂ : τ = ρ := funext hτ
  subst F b τ
  have hi : Prod.map (along (rfl : m = m) (Fin.cast (rfl : k = k))) (id : Fin H → Fin H) = id := by
    funext ⟨i,j⟩
    rcases i with i|i|i <;> rfl
  rw [hi,rename_id]
  rfl

end HTProof.Pairing.TestField
end

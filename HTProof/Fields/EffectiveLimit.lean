module

public import HTProof.Fields.ConnectedExpansion

/-!
# The effective functional and its two limits

Layer D, statement D2 on finite presentations. The small scale
limit is the integrated evaluation of the given words. The bounds
are uniform on every bounded interval of positive upper scales,
after applying any linear functional to the coefficients.

The sums here are without the sign `χ` of `SPEC.md`, section 4.3, which
is `1` for `H+T` odd. `WickAction.lean` has the sums with this sign.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct Operator JetWord IntegralSum TestIntegral Filter Topology
open scoped Classical

variable {ι R σ J β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ]
  [Fintype J] [Fintype β] {H T : ℕ}

namespace TestField

variable {odd : ι → Bool} (φ : TestField odd H T σ J)

def integrateWord (x : JetWord ι H) : Grassmann σ :=
  let P := tensorJets x.jet
  ∑ p ∈ P.support, P.coeff p •
    ∑ j : Fin x.len → J, vertexIntegral
      (φ.remainderForm x.label j (fun _ : Fin x.len => (0 : Fin 1)) (Finsupp.toMultiset p).toList) •
        φ.coefficient x.label j

theorem vertexTerm_bare (r : R) (x : JetWord ι H) :
    value bare (φ.vertexTerm r x) = φ.integrateWord x ⊗ₜ[ℂ] r := by
  simp only [vertexTerm,vertexWord,integrateWord,map_sum,map_smul,value_single,bare,
    TensorProduct.sum_tmul,← TensorProduct.smul_tmul']

end TestField

namespace Operator.PairingData

variable (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ)

def interaction : Response σ R := ∑ i, φ.integrateWord (X i) ⊗ₜ[ℂ] c i

def regulatedW (ε L : ℝ) : Response σ R := value (regulated ε L) (G.expansion φ h X v c b)

def effectiveW (L : ℝ) : Response σ R := value (effective L) (G.expansion φ h X v c b)

theorem expansion_bare : value bare (G.expansion φ h X v c b) = G.interaction φ X c := by
  rw [expansion,map_add,connected_bare,add_zero,map_sum]
  exact Finset.sum_congr rfl fun i _ => φ.vertexTerm_bare _ _

/-- D2(a). Joint absolute convergence in every position and time. -/
theorem regulated_absolute {ε L : ℝ} (hε : 0 < ε) (_hL : ε < L) :
    ∀ d ∈ (G.expansion φ h X v c b).support, TestIntegral.absolute ε L d := by
  exact (G.expansion φ h X v c b).absolute hε L

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)
  (hd : 0 < H+T)
include hd

/-- D2(b). No subtraction in the limit at fixed upper scale. -/
theorem tendsto_regulatedW {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (G.regulatedW φ h X v c b ε L)) (𝓝[>] 0)
      (𝓝 (p (G.effectiveW φ h X v c b L))) :=
  (G.expansion φ h X v c b).cutoff p hd hL

/-- D2(c). Only the integrated interaction survives. -/
theorem tendsto_effectiveW :
    Tendsto (fun L => p (G.effectiveW φ h X v c b L)) (𝓝[>] 0)
      (𝓝 (p (G.interaction φ X c))) := by
  rw [← G.expansion_bare φ h X v c b]
  exact (G.expansion φ h X v c b).small p hd

theorem effectiveW_bound (f : Response σ R →ₗ[ℂ] ℂ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ Λ →
      ‖f (G.effectiveW φ h X v c b L) - f (G.interaction φ X c)‖ ≤ C * Real.sqrt L := by
  rw [← G.expansion_bare φ h X v c b]
  exact (G.expansion φ h X v c b).small_bound hd f hΛ

end Operator.PairingData
end HTProof.Pairing
end

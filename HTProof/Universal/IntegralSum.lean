module

public import HTProof.Universal.TestIntegral

/-!
# Finite sums of connected test integrals

Layer U, for D2 and D3. The coefficients may take values in any
complex vector space. Limits can be read after any linear map to
a topological vector space, without choosing a norm on the source.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Filter Topology TestIntegral
open scoped Classical

abbrev IntegralSum (H T : ℕ) (M : Type) [AddCommGroup M] := TestIntegral H T →₀ M

namespace IntegralSum

variable {H T : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

def value (f : TestIntegral H T → ℂ) : IntegralSum H T M →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun d => f d • LinearMap.id

theorem value_single (f : TestIntegral H T → ℂ) (d : TestIntegral H T) (x : M) :
    value f (Finsupp.single d x) = f d • x := by
  rw [value,Finsupp.lsum_single]
  rfl

variable (s : IntegralSum H T M)

theorem value_eq (f : TestIntegral H T → ℂ) : value f s = ∑ d ∈ s.support, f d • s d := rfl

omit [Module ℂ M] in
theorem absolute {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∀ d ∈ s.support, TestIntegral.absolute ε L d :=
  fun d _ => d.integrable hε L

theorem stokes {ε L : ℝ} (hε : 0 < ε) (hL : ε ≤ L) :
    value (defect ε L) s = value (lower ε L) s := by
  rw [show defect ε L = (lower ε L : TestIntegral H T → ℂ) from
    funext fun d => d.stokes hε hL]

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (φ : M →ₗ[ℂ] N)

theorem limit {A : Type} {l : Filter A} {f : A → TestIntegral H T → ℂ}
    {g : TestIntegral H T → ℂ} (h : ∀ d, Tendsto (fun t => f t d) l (𝓝 (g d))) :
    Tendsto (fun t => φ (value (f t) s)) l (𝓝 (φ (value g s))) := by
  simp only [value_eq,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (h d).smul tendsto_const_nhds

variable (hd : 0 < H+T)
include hd

theorem cutoff {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => φ (value (regulated ε L) s)) (𝓝[>] 0)
      (𝓝 (φ (value (effective L) s))) :=
  s.limit φ (fun d => d.cutoff hd hL)

theorem small :
    Tendsto (fun L => φ (value (effective L) s)) (𝓝[>] 0) (𝓝 (φ (value bare s))) :=
  s.limit φ (fun d => d.small hd)

theorem ward {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => φ (value (defect ε L) s)) (𝓝[>] 0)
      (𝓝 (φ (value (insertion L) s))) :=
  s.limit φ (fun d => d.ward hd hL)

theorem ward_small :
    Tendsto (fun L => φ (value (insertion L) s)) (𝓝[>] 0) (𝓝 (φ (value diagonal s))) :=
  s.limit φ (fun d => d.ward_small hd)

theorem small_bound (p : M →ₗ[ℂ] ℂ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ Λ →
      ‖p (value (effective L) s) - p (value bare s)‖ ≤ C * Real.sqrt L := by
  choose C hC hb using fun d : TestIntegral H T => d.small_bound hd hΛ
  refine ⟨∑ d ∈ s.support, C d * ‖p (s d)‖,
    Finset.sum_nonneg (fun d _ => mul_nonneg (hC _) (norm_nonneg _)),fun L hL h => ?_⟩
  rw [value_eq,value_eq,map_sum,map_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_smul,map_smul,← sub_smul,norm_smul,mul_right_comm (C d)]
  exact mul_le_mul_of_nonneg_right (hb d L hL h) (norm_nonneg _)

end IntegralSum
end HTProof
end

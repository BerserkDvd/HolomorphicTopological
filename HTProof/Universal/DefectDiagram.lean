module

public import HTProof.Universal.DefectTest
public import HTProof.Universal.IntegralSum

/-!
# Finite sums of connected diagrams meeting a defect

Section 7, U8 and D2. Package the mixed terms with at least one edge.
The bare vertices and the purely bulk expansion are kept separately.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical

structure Diagram (h t r s : ℕ) where
  n : ℕ
  m : ℕ
  k : ℕ
  D : Finset (Fin n)
  marked : D.Nonempty
  G : Graph n (m+1)
  connected : G.Connected
  a : TestForm n (h+r) (t+s)
  test : IsTestData a
  q : Fin k → Fin (m+1) × Fin (h+r)

variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

namespace Diagram
variable (d : Diagram h t r s)

def density := integrand d.D d.G h t r s d.q d.a

theorem converges (hc : 0 < r+s) : Converges d.density :=
  test_converges d.q d.connected d.marked hc d.test

def absolute (ε L : ℝ) :=
  IntegrableOn d.density (Set.univ ×ˢ timeBox (d.m+1) ε L) (volume.prod volume)

theorem integrable (hc : 0 < r+s) {ε : ℝ} (hε : 0 < ε) (L : ℝ) : d.absolute ε L := by
  refine (d.converges hc).box isCompact_Icc ?_
  exact fun _ hu e => hε.trans_le (hu.1 e)

end Diagram

abbrev Series (h t r s : ℕ) (M : Type) [AddCommGroup M] := Diagram h t r s →₀ M

namespace Series

def eval (f : Diagram h t r s → ℂ) : Series h t r s M →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun d => f d • LinearMap.id

variable (x : Series h t r s M)

def atCutoff (ε L : ℝ) : M := eval (fun d => regulated d.density L ε) x

def effective (L : ℝ) : M := eval (fun d => value d.density L) x

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N) (hc : 0 < r+s)

include hc

theorem limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.atCutoff ε L)) (𝓝[>] 0) (𝓝 (p (x.effective L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [atCutoff,effective,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => ((d.converges hc).limit hL).smul tendsto_const_nhds

theorem small : Tendsto (fun L => p (x.effective L)) (𝓝[>] 0) (𝓝 0) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [effective,he,map_sum,map_smul]
  simpa only [zero_smul,Finset.sum_const_zero] using
    tendsto_finsetSum x.support (fun d _ => ((d.converges hc).small).smul
      (tendsto_const_nhds (x := p (x d))))

theorem error (f : M →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 → ‖f (x.effective L)‖ ≤ C * Real.sqrt L := by
  choose C hC hb using fun d : Diagram h t r s => (d.converges hc).error
  refine ⟨∑ d ∈ x.support, C d * ‖f (x d)‖,
    Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (norm_nonneg _),fun L hL h1 => ?_⟩
  change ‖f (∑ d ∈ x.support, value d.density L • x d)‖ ≤ _
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_smul,norm_smul,mul_right_comm (C d)]
  exact mul_le_mul_of_nonneg_right (hb d L hL h1) (norm_nonneg _)

end Series
end HTProof.Graph.Defect
end

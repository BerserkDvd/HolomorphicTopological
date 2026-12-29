module

public import HTProof.Universal.DefectTest
public import HTProof.Universal.SingleVertex

/-!
# Connected graphs with a vertex on the defect

Layer U, for statement U8(a), (b) of `SPEC.md`, section 7. A `Diagram` is a connected graph with at
least one edge and at least one vertex on the defect, together with a test form and a word of
derivatives in the shifts of the edges. All edges are bulk edges. The defect has codimension
`r+s ≥ 1` in the statements below. Graphs without edges and graphs with all vertices in the bulk are
treated separately.

The integral of a diagram over the positions and the times in `[ε, L]` converges absolutely for
`ε > 0` (`Diagram.integrable`). Integrated first over the positions and then over the times it also
converges for `ε = 0` (`Diagram.converges`).

A `Series` is a finite linear combination of diagrams with coefficients in a complex vector space.
This space has no topology, so the limits are stated after an arbitrary linear map to a topological
vector space. The sum of the integrals of the diagrams has a limit for `ε → 0` (`Series.limit`), and
this limit tends to zero with the scale `L` (`Series.small`). For `L ≤ 1` its linear functionals are
at most multiples of `√L` (`Series.error`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical

/-- A connected graph with an edge and with a vertex on the defect, a test form, and a word of
derivatives in the shifts of the edges. The bulk is `ℂ^(h+r) × ℝ^(t+s)` and the defect
`ℂ^h × ℝ^t`. -/
structure Diagram (h t r s : ℕ) where
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of edges minus one. -/
  m : ℕ
  /-- The number of derivatives in the shifts. -/
  k : ℕ
  /-- The vertices on the defect. -/
  D : Finset (Fin n)
  /-- There is a vertex on the defect. -/
  marked : D.Nonempty
  /-- The graph. -/
  G : Graph n (m+1)
  /-- The graph is connected. -/
  connected : G.Connected
  /-- The test form, a form in the positions of all vertices in the bulk. -/
  a : TestForm n (h+r) (t+s)
  /-- The form `a` is a test form in the sense of `SPEC.md`, section 3.2. -/
  test : IsTestData a
  /-- The edge and the holomorphic direction of each derivative in the shifts. -/
  q : Fin k → Fin (m+1) × Fin (h+r)

variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

namespace Diagram
variable (d : Diagram h t r s)

/-- The integrand of the diagram as a function of the positions and times: the top coefficient of
the test form times the product of the propagators, with the factors of the derivatives in the
shifts and the normalization of the volume. -/
def density := integrand d.D d.G h t r s d.q d.a

/-- **The integral of a diagram converges**, first over the positions and then over the times. -/
theorem converges (hc : 0 < r+s) : Converges d.density :=
  test_converges d.q d.connected d.marked hc d.test

/-- The integrand is absolutely integrable over the positions and the times in `[ε, L]`. -/
def absolute (ε L : ℝ) :=
  IntegrableOn d.density (Set.univ ×ˢ timeBox (d.m+1) ε L) (volume.prod volume)

/-- **With a cutoff `ε > 0`** the integral over the positions and times converges absolutely. -/
theorem integrable (hc : 0 < r+s) {ε : ℝ} (hε : 0 < ε) (L : ℝ) : d.absolute ε L := by
  refine (d.converges hc).box isCompact_Icc ?_
  exact fun _ hu e => hε.trans_le (hu.1 e)

end Diagram

/-- Finite linear combinations of diagrams with coefficients in `M`. -/
abbrev Series (h t r s : ℕ) (M : Type) [AddCommGroup M] := Diagram h t r s →₀ M

namespace Series

/-- The linear extension of a function `f` of diagrams: the sum of the coefficients of a series,
each multiplied by the value of `f` at its diagram. -/
def eval (f : Diagram h t r s → ℂ) : Series h t r s M →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun d => f d • LinearMap.id

variable (x : Series h t r s M)

/-- The sum of the integrals of the diagrams with the times in `[ε, L]`. -/
def atCutoff (ε L : ℝ) : M := eval (fun d => regulated d.density L ε) x

/-- The sum of the integrals of the diagrams with the times in `(0, L]`. -/
def effective (L : ℝ) : M := eval (fun d => value d.density L) x

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N) (hc : 0 < r+s)

include hc

/-- **The cutoff can be removed** in a series, after any linear map `p` to a topological vector
space. -/
theorem limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.atCutoff ε L)) (𝓝[>] 0) (𝓝 (p (x.effective L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [atCutoff,effective,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => ((d.converges hc).limit hL).smul tendsto_const_nhds

/-- **The value of a series tends to zero** with the scale `L`, after any linear map `p` to a
topological vector space. -/
theorem small : Tendsto (fun L => p (x.effective L)) (𝓝[>] 0) (𝓝 0) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [effective,he,map_sum,map_smul]
  simpa only [zero_smul,Finset.sum_const_zero] using
    tendsto_finsetSum x.support (fun d _ => ((d.converges hc).small).smul
      (tendsto_const_nhds (x := p (x d))))

/-- Every linear functional of the value of a series at the scale `L ≤ 1` is at most a multiple of
`√L`. -/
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

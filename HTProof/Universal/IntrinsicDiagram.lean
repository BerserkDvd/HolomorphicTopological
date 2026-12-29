module

public import HTProof.Universal.IntrinsicTest
public import HTProof.Universal.SingleVertex

/-!
# Graphs with vertices in the bulk and on the defect

Layer U, for statements U8(a) and U8(b) of `SPEC.md` with a defect (section 7). A `Diagram` is a
connected graph with an edge, with at least one vertex on the defect and one in the bulk, a set `E`
of defect edges, a test form and derivatives in the shifts. A `Series` is a finite linear
combination of such graphs with coefficients in a vector space. Let the defect be smaller than the
bulk.

* `Diagram.integrable`: with a cutoff `ε > 0` the integral over the positions and the times in
  `[ε,L]` converges absolutely.
* `Series.limit`: for `ε → 0` the sum of the integrals tends to the sum of the integrals over the
  times in `(0,L]` (`effective`), after every linear map of the coefficients to a topological vector
  space. No counterterm is needed.
* `Series.small`, `Series.error`: for `L → 0` this sum tends to zero, and for `L ≤ 1` every linear
  functional of it is at most a multiple of `√L`.

In statement D8 the graphs with vertices of both kinds give a sum `Series`. The graphs with all
vertices in the bulk, or all on the defect, are not included here.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical

/-- A connected graph with at least one edge, with vertices in the bulk and on the defect, a set of
defect edges, a test form and derivatives in the shifts. -/
structure Diagram (h t r s : ℕ) where
  /-- The number of the vertices. -/
  n : ℕ
  /-- The number of the edges, minus one. -/
  m : ℕ
  /-- The number of the derivatives in the shifts. -/
  k : ℕ
  /-- The vertices on the defect. -/
  D : Finset (Fin n)
  /-- There is a vertex on the defect. -/
  marked : D.Nonempty
  /-- There is a vertex in the bulk. -/
  unmarked : Dᶜ.Nonempty
  /-- The graph. -/
  G : Graph n (m+1)
  /-- The graph is connected. -/
  connected : G.Connected
  /-- The defect edges. -/
  E : Finset (Fin (m+1))
  /-- A defect edge joins two vertices on the defect. -/
  allowed : E ⊆ G.edgeSet D
  /-- The test form. -/
  a : TestForm n (h+r) (t+s)
  /-- The test form is smooth with bounded derivatives, and has compact support in the position of
  one vertex. -/
  test : IsTestData a
  /-- The derivatives in the shifts: an edge and a holomorphic direction for each of them. -/
  q : Fin k → Fin (m+1) × Fin (h+r)

variable {h t r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

namespace Diagram
variable (d : Diagram h t r s)

/-- The density of the integral of the graph in the positions and the times. -/
def density := Intrinsic.density d.D d.G d.E h t r s d.q d.a Finset.univ

/-- The integral of the graph converges, first over the positions and then over the times. -/
theorem converges (hc : 0 < r+s) : Converges d.density :=
  test_converges d.connected d.marked d.unmarked d.allowed hc d.q d.test Finset.univ

/-- The statement that the integral over the positions and the times in `[ε,L]` converges
absolutely. -/
def absolute (ε L : ℝ) :=
  IntegrableOn d.density (Set.univ ×ˢ timeBox (d.m+1) ε L) (volume.prod volume)

/-- **Absolute convergence with a cutoff** `ε > 0`. -/
theorem integrable (hc : 0 < r+s) {ε : ℝ} (hε : 0 < ε) (L : ℝ) : d.absolute ε L := by
  refine (d.converges hc).box isCompact_Icc ?_
  exact fun _ hu e => hε.trans_le (hu.1 e)

end Diagram

/-- Finite linear combinations of graphs with coefficients in the vector space `M`. -/
abbrev Series (h t r s : ℕ) (M : Type) [AddCommGroup M] := Diagram h t r s →₀ M

namespace Series

/-- The sum of the coefficients of a linear combination of graphs, each multiplied by the value of
the function `f` at its graph. -/
def eval (f : Diagram h t r s → ℂ) : Series h t r s M →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun d => f d • LinearMap.id

variable (x : Series h t r s M)

/-- The sum of the integrals over the times in `[ε,L]`. -/
def atCutoff (ε L : ℝ) : M := eval (fun d => regulated d.density L ε) x

/-- The sum of the integrals over the times in `(0,L]`. -/
def effective (L : ℝ) : M := eval (fun d => value d.density L) x

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N) (hc : 0 < r+s)

include hc

/-- **The cutoff can be removed**: for `ε → 0` the integrals over `[ε,L]` tend to those over
`(0,L]`, for every linear map `p` of the coefficients to a topological vector space. -/
theorem limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (x.atCutoff ε L)) (𝓝[>] 0) (𝓝 (p (x.effective L))) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [atCutoff,effective,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => ((d.converges hc).limit hL).smul tendsto_const_nhds

/-- For `L → 0` the sum of the integrals over `(0,L]` tends to zero, for every linear map `p` of the
coefficients to a topological vector space. -/
theorem small : Tendsto (fun L => p (x.effective L)) (𝓝[>] 0) (𝓝 0) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [effective,he,map_sum,map_smul]
  simpa only [zero_smul,Finset.sum_const_zero] using
    tendsto_finsetSum x.support (fun d _ => ((d.converges hc).small).smul
      (tendsto_const_nhds (x := p (x d))))

/-- For `0 < L ≤ 1` the sum of the integrals is bounded by a multiple of `√L`, for every linear
functional `f` of the coefficients. -/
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
end HTProof.Graph.Defect.Intrinsic
end

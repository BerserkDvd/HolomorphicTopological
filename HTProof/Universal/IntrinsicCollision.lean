module

public import HTProof.Universal.IntrinsicLocalFace

/-!
# The contribution of the whole graph to the limit of the lower faces

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `d` be a connected graph
with vertices in the bulk and on the defect and with defect edges. The defect is smaller than the
bulk. The contribution of the whole graph is the limit of the anomaly at the scale `L` for `L → 0`
(`collision`).

* `collapse`: the limit exists.
* `collision_local`: as a function of the test form it is a finite linear combination of integrals
  over the defect of holomorphic derivatives of the coefficients of the test form, on the diagonal
  (`jetSpan`).
* `collision_zero`: it is zero unless the graph satisfies the counting conditions of a tight graph.
* `lower_collapse`: it is also the limit for `L → 0` of the limits of the lower faces for `ε → 0`.

At a fixed scale `L` proper subgraphs contribute too (`IntrinsicAllCuts.lean`). The statements in
the namespace `Series` are for finite sums of graphs with coefficients in a vector space.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s)

/-- The graph with the test form `b` in place of its own. -/
def retest (b : Probe d.n h t r s) : Diagram h t r s :=
  { d with a := b.a, test := b.test }

/-- **The contribution of the whole graph**: the limit of the anomaly at the scale `L` for
`L → 0`. -/
def collision := limUnder (𝓝[>] (0 : ℝ)) d.anomaly

variable (hc : 0 < r+s)
include hc

/-- For a tight graph the integral over the upper face `t_e = L` tends for `L → 0` to a functional
of the test form in `jetSpan`, that is, to a finite linear combination of integrals over the defect
of holomorphic derivatives of its coefficients, on the diagonal. -/
theorem local_face (ht : d.Tight) (e : Fin (d.m+1)) :
    ∃ p ∈ jetSpan d.D h t r s, ∀ b, Tendsto ((d.retest b).upper e) (𝓝[>] 0) (𝓝 (p b)) := by
  have hk : (Finset.univ.erase e).card = d.m := by simp
  obtain ⟨p,hp,hl⟩ := (component_localizes d.connected d.marked hk ht d.q).2
  let P := fun u b => d.faceSign e * p (faceTimes e u) b
  have hP : Formula d.D P := (hp.pull (faceTimes e)).mul (fun _ => d.faceSign e)
  have ht' (b : Probe d.n h t r s) (u) (hu : u ∈ timeCube d.m) :
      Tendsto (fun L => (d.retest b).rescaled e L u) (𝓝[>] 0) (𝓝 (P u b)) := by
    change Tendsto (fun L : ℝ => L ^ d.m • (d.faceSign e * integratePos
      (Intrinsic.density d.D d.G d.E h t r s d.q b.a (Finset.univ.erase e))
      (Fin.insertNth (α := fun _ => ℝ) e L (L • u)))) _ _
    simp only [insertNth_scale,← mul_smul_comm]
    exact (hl b _ (faceTimes_pos e hu)).const_mul _
  have ha (b) := (d.retest b).critical_limit hc ht e (fun u => P u b) (ht' b)
  exact ⟨_,hP.integrate (volume.restrict (timeCube d.m)) (fun b => (ha b).1),fun b => (ha b).2⟩

/-- For `L → 0` the anomaly at the scale `L` tends to a functional of the test form in `jetSpan`. -/
theorem local_limit :
    ∃ p ∈ jetSpan d.D h t r s, ∀ b, Tendsto (d.retest b).anomaly (𝓝[>] 0) (𝓝 (p b)) := by
  by_cases ht : d.Tight
  · choose p hp h using d.local_face hc ht
    refine ⟨∑ e, p e,Submodule.sum_mem _ (fun e _ => hp e),fun b => ?_⟩
    have hlt := (tendsto_finsetSum Finset.univ fun e _ => h e b).sub
      (((d.retest b).kinetic_converges hc).small.const_mul ((-1 : ℂ)^d.positionDegree))
    rw [mul_zero,sub_zero] at hlt
    rw [Finset.sum_apply]
    exact hlt
  · exact ⟨0,Submodule.zero_mem _,fun b => (d.retest b).anomaly_small hc ht⟩

/-- As a function of the test form the contribution of the whole graph is a finite linear
combination of integrals over the defect of holomorphic derivatives of its coefficients, on the
diagonal. -/
theorem collision_local : (fun b => (d.retest b).collision) ∈ jetSpan d.D h t r s := by
  obtain ⟨p,hp,h⟩ := d.local_limit hc
  rwa [show (fun b => (d.retest b).collision) = p from funext fun b => (h b).limUnder_eq]

/-- The limit of the anomaly for `L → 0` exists. -/
theorem collapse : Tendsto d.anomaly (𝓝[>] 0) (𝓝 d.collision) := by
  obtain ⟨p,_,h⟩ := d.local_limit hc
  have ht : Tendsto d.anomaly (𝓝[>] 0) (𝓝 (p ⟨d.a,d.test⟩)) := h ⟨d.a,d.test⟩
  rwa [collision,ht.limUnder_eq]

/-- The contribution of the whole graph is zero if the graph does not satisfy the counting
conditions of a tight graph. -/
theorem collision_zero (hn : ¬ d.Tight) : d.collision = 0 := (d.anomaly_small hc hn).limUnder_eq

/-- The contribution of the whole graph is the limit for `L → 0` of the limits of the lower faces
for `ε → 0`. -/
theorem lower_collapse :
    Tendsto (fun L => limUnder (𝓝[>] (0 : ℝ)) (fun ε => d.lower ε L))
      (𝓝[>] 0) (𝓝 d.collision) :=
  (d.collapse hc).congr' (eventually_nhdsWithin_of_forall fun _ hL =>
    (d.lower_limit hc hL).limUnder_eq.symm)

end Diagram

namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)
  {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N)

/-- The contributions of the whole graphs, for a finite sum of graphs with coefficients in a vector
space. -/
def collision : M := eval Diagram.collision x

/-- For a finite sum of graphs the anomaly tends for `L → 0` to the contributions of the whole
graphs, for every linear map `p` of the coefficients to a topological vector space. -/
theorem collapse (hc : 0 < r+s) :
    Tendsto (fun L => p (x.anomaly L)) (𝓝[>] 0) (𝓝 (p x.collision)) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.collapse hc).smul tendsto_const_nhds

/-- Only the tight graphs of a finite sum contribute to `collision`. -/
theorem collision_eq (hc : 0 < r+s) :
    x.collision = ∑ d ∈ x.support.filter (fun d => d.Tight), d.collision • x d := by
  change (∑ d ∈ x.support, d.collision • x d) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split
  · rfl
  · next hn => rw [d.collision_zero hc hn,zero_smul]

end Series
end HTProof.Graph.Defect.Intrinsic
end

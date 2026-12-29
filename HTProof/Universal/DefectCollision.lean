module

public import HTProof.Universal.DefectLocalFace

/-!
# The limit of the anomaly at small scales

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The anomaly of a connected
graph with a vertex on the defect has a limit as the scale `L` tends to zero, `Diagram.collision`.
This is the term of the whole graph in U8(d), in which all vertices meet at one point of the defect.

* As a functional of the test form, this limit is a finite linear combination of integrals over the
  defect of holomorphic derivatives of the coefficients of the test form, where all vertices have
  the same position (`Diagram.collision_local`). The space of these functionals is `jetSpan`.
* It is zero unless the graph is tight (`Diagram.collision_zero`).
* It is also the limit for `L → 0` of the sum of the lower faces, after the cutoff `ε` is removed
  (`Diagram.lower_collapse`).

At a positive scale the anomaly also has contributions of proper subgraphs (`DefectResidue.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {h t r s : ℕ}

namespace Diagram
variable (d : Diagram h t r s)

/-- The same graph with the test form `b`. Test forms are the elements of `Probe`. -/
def retest (b : Probe d.n h t r s) : Diagram h t r s :=
  { d with a := b.a, test := b.test }

/-- The limit of the anomaly of the graph as the scale `L` tends to zero. -/
def collision := limUnder (𝓝[>] (0 : ℝ)) d.anomaly

variable (hc : 0 < r+s)
include hc

/-- For a tight graph the integral over every upper face has a limit as `L → 0`. As a functional of
the test form it is a finite linear combination of integrals over the defect of holomorphic
derivatives (`jetSpan`). -/
theorem local_face (ht : d.Tight) (e : Fin (d.m+1)) :
    ∃ p ∈ jetSpan d.D h t r s, ∀ b, Tendsto ((d.retest b).upper e) (𝓝[>] 0) (𝓝 (p b)) := by
  have hk : (Finset.univ.erase e).card = d.m := by simp
  obtain ⟨p,hp,hl⟩ := (component_localizes d.connected d.marked ht hk d.q hc).2
  let P := fun u b => d.faceSign e * p (faceTimes e u) b
  have hP : Formula d.D P := (hp.pull (faceTimes e)).mul (fun _ => d.faceSign e)
  have ht' (b : Probe d.n h t r s) (u) (hu : u ∈ timeCube d.m) :
      Tendsto (fun L => (d.retest b).rescaled e L u) (𝓝[>] 0) (𝓝 (P u b)) := by
    change Tendsto (fun L : ℝ => L ^ d.m • (d.faceSign e * integratePos
      (componentDensity d.D d.G h t r s d.q b.a (Finset.univ.erase e))
      (Fin.insertNth (α := fun _ => ℝ) e L (L • u)))) _ _
    simp only [insertNth_scale,← mul_smul_comm]
    exact (hl b _ (faceTimes_pos e hu)).const_mul _
  have ha (b) := (d.retest b).critical_limit hc ht e (fun u => P u b) (ht' b)
  exact ⟨_,hP.integrate (volume.restrict (timeCube d.m)) (fun b => (ha b).1),fun b => (ha b).2⟩

/-- The anomaly has a limit as `L → 0`. As a functional of the test form it is also in `jetSpan`. -/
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

/-- **The limit is local**: as a functional of the test form it is a finite linear combination of
integrals over the defect of holomorphic derivatives of the coefficients of the test form, with all
vertices at the same position. -/
theorem collision_local : (fun b => (d.retest b).collision) ∈ jetSpan d.D h t r s := by
  obtain ⟨p,hp,h⟩ := d.local_limit hc
  rwa [show (fun b => (d.retest b).collision) = p from funext fun b => (h b).limUnder_eq]

/-- **The anomaly of a graph tends to `collision`** as the scale `L` tends to zero. -/
theorem collapse : Tendsto d.anomaly (𝓝[>] 0) (𝓝 d.collision) := by
  obtain ⟨p,_,h⟩ := d.local_limit hc
  have ht : Tendsto d.anomaly (𝓝[>] 0) (𝓝 (p ⟨d.a,d.test⟩)) := h ⟨d.a,d.test⟩
  rwa [collision,ht.limUnder_eq]

/-- The limit is zero if the graph is not tight. -/
theorem collision_zero (hn : ¬ d.Tight) : d.collision = 0 := (d.anomaly_small hc hn).limUnder_eq

/-- The limit `ε → 0` of the sum of the lower faces tends to `collision` for `L → 0`. -/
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

/-- The sum of the limits for a finite linear combination of graphs. -/
def collision : M := eval Diagram.collision x

/-- **The anomaly of a finite linear combination of graphs** tends to `collision`, after any linear
map `p` to a topological vector space. -/
theorem collapse (hc : 0 < r+s) :
    Tendsto (fun L => p (x.anomaly L)) (𝓝[>] 0) (𝓝 (p x.collision)) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,collision,he,map_sum,map_smul]
  exact tendsto_finsetSum _ fun d _ => (d.collapse hc).smul tendsto_const_nhds

/-- Only the tight graphs contribute to the limit. -/
theorem collision_eq (hc : 0 < r+s) :
    x.collision = ∑ d ∈ x.support.filter (fun d => d.Tight), d.collision • x d := by
  change (∑ d ∈ x.support, d.collision • x d) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split
  · rfl
  · next hn => rw [d.collision_zero hc hn,zero_smul]

end Series
end HTProof.Graph.Defect
end

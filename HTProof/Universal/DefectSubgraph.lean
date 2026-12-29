module

public import HTProof.Universal.DefectRadial
public import HTProof.Universal.DefectSmear
public import HTProof.Universal.DefectWindow

/-!
# The flux near the face of a subgraph, as a flux of the induced graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a connected graph with a vertex on the defect, and let `τ(G[C]) = 0`. For fixed positive times `τ`
of the edges outside the induced graph `G[C]`, let `Diagram.fixed` be the integral of the flux of
the graph over the times at which the edges in `G[C]` have times at most `a`, one of them equal to
`a`.

* `fixed_subgraph`: for every `a > 0` this is the integral of the flux of `G[C]` over the upper
  faces of the cube `(0,a]` of its times (`subgraphFlux`). The test form is a constant form times
  the integral `smear` over the positions of the other vertices.
* `subgraph_limit`: for a set `Cluster` this flux, integrated over the times `τ` in `(c,L]`, has a
  limit for `a → 0`.
* `scalar_upper`, `scalar_collision`: let the test form be a constant form times a function `f`.
  Then the sum of the integrals over the upper faces of the cube `(0,a]` is given by the integrals
  `scalarFlow` of a kernel times `f`, and it tends for `a → 0` to the contribution `collision` of
  the whole graph.

For the two limits the defect must be smaller than the bulk. Here `rimFlux F a` is the sum over `e`
of the integrals of `F e` over the upper faces `t_e = a` of the cube `(0,a]`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {h t r s : ℕ}

/-- A constant factor can be taken out of the integral over the upper faces of the cube. -/
theorem rimFlux_mul {k : ℕ} (F : Fin k → Times k → ℂ) (c : ℂ) (a : ℝ) :
    rimFlux (fun i u => c * F i u) a = c * rimFlux F a := by
  cases k with
  | zero => simp [rimFlux]
  | succ k =>
    rw [rimFlux,rimFlux,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_timeCube fun u _ => mul_left_comm _ _ _

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))

/-- If the test form of a graph is a constant form `b` times a function `f`, the sum of its
integrals over the upper faces of the cube `(0,a]` is given by the integrals `scalarFlow` of a
kernel times `f`. -/
theorem scalar_upper (b : Grassmann (PosDir d.n (h+r) (t+s)))
    (f : JointSpace d.n d.Dᶜ.card h t r s → ℂ)
    (hf : ∀ z, d.a (merge d.D h t r s z) = f z • b) {a : ℝ} (ha : 0 < a) :
    ((-1 : ℂ)^d.positionDegree * normalization d.D h r) *
      rimFlux (scalarFlow d.D d.G d.q b f) a = ∑ e, d.upper e a := by
  rw [← d.radial_upper ha,← rimFlux_mul,rimFlux,rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  apply setIntegral_congr_fun measurableSet_timeCube
  intro u hu
  have hv : Fin.insertNth (α := fun _ => ℝ) e a (a • u) ∈ posTimes (d.m+1) :=
    insertNth_pos e ha fun i => mul_pos ha (hu i (Set.mem_univ _)).1
  dsimp only
  congr 1
  rw [vector,flow,scalarFlow,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace (D := d.D) d.q d.a (z,Fin.insertNth (α := fun _ => ℝ) e a (a • u)) hv]
  simp only [pointPair,ambient,hf,map_smul,smul_eq_mul]
  ring

/-- If the test form of a graph is a constant form `b` times a function `f`, the sum of its
integrals over the upper faces of the cube `(0,a]`, written with `scalarFlow`, tends for `a → 0` to
the contribution `collision` of the whole graph. -/
theorem scalar_collision (hc : 0 < r+s) (b : Grassmann (PosDir d.n (h+r) (t+s)))
    (f : JointSpace d.n d.Dᶜ.card h t r s → ℂ)
    (hf : ∀ z, d.a (merge d.D h t r s z) = f z • b) :
    Tendsto (fun a => ((-1 : ℂ)^d.positionDegree * normalization d.D h r) *
      rimFlux (scalarFlow d.D d.G d.q b f) a) (𝓝[>] 0) (𝓝 d.collision) := by
  refine (d.radial_limit hc).congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  exact (d.radial_upper ha).trans (d.scalar_upper b f hf ha).symm

/-- The integral of the flux of the induced graph `G[C]` over the upper faces of the cube `(0,a]`,
for the constant form `b` times the integral `smear` over the positions of the vertices outside `C`.
The other edges have the times `τ`. -/
def subgraphFlux (b : Grassmann (PosDir C.card (h+r) (t+s)))
    (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s))
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (a : ℝ) :=
  ((-1 : ℂ)^d.positionDegree * normalization d.D h r) *
    rimFlux (scalarFlow (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b
      (smear d.D d.G C d.q d.a y τ)) a

/-- **The reduction to the induced graph.** If `τ(G[C]) = 0`, there are constant forms `b` and `y`
such that, for all positive times `τ` of the other edges and all `a > 0`, the integral `fixed` of
the flux of the graph at the scale `a` is `subgraphFlux`. -/
theorem fixed_subgraph (ht : tau d.D d.G C h t r s = 0) :
    ∃ (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s)),
    ∀ (τ : ↥(d.G.edgeSet C)ᶜ → ℝ), (∀ i, 0 < τ i) → ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.subgraphFlux C b y τ a := by
  obtain ⟨b,y,hy⟩ := smear_flow d.D d.G C d.q d.a d.connected d.test ht
  exact ⟨b,y,fun τ hτ a ha => radial_inner (d.G.innerEdge C).toEquiv d.vector _ _ hτ
    (fun ν hp he i => (congrArg _ (hy τ ν hp he i)).trans (mul_assoc _ _ _).symm) ha⟩

/-- For a set `Cluster` the flux of the induced graph, integrated over the times `τ` in `(c,L]` of
the other edges, tends to `traceAt` for `a → 0`. -/
theorem subgraph_limit (hc : 0 < r+s) (ha : d.Cluster C) :
    ∃ (b : Grassmann (PosDir C.card (h+r) (t+s)))
      (y : Grassmann (Dir (innerMarks d.D C) (d.G.edgeSet C).card h t r s)),
    ∀ {L c : ℝ}, 0 < c → c < L →
      Tendsto (fun a => ∫ τ in BoxTrace.window (d.G.edgeSet C) c L, d.subgraphFlux C b y τ a)
        (𝓝[>] 0) (𝓝 (d.traceAt (d.G.edgeSet C) L c)) := by
  obtain ⟨b,y,h⟩ := d.fixed_subgraph C ha.tight
  refine ⟨b,y,?_⟩
  intro L c hp hl
  refine (d.separated_trace hc hp hl (d.G.edgeSet_proper d.connected ha.proper)).1.congr'
    (eventually_nhdsWithin_of_forall fun a h₀ => ?_)
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ =>
    h τ (fun i => hp.trans (hτ i (Set.mem_univ _)).1) _ h₀

end Diagram
end HTProof.Graph.Defect
end

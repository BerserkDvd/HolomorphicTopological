module

public import HTProof.Universal.DefectScale
public import HTProof.Universal.DefectStokes

/-!
# The collision of all vertices of a graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Consider a connected graph with
a vertex on the defect (`Diagram`), and let the scale `L` tend to zero. The limit depends on the
numbers `τ` of the whole graph (`Diagram.excess`) and of its induced graphs.

* The graph is tight (`Diagram.Tight`) if `τ` is zero for the whole graph and nonnegative for every
  set of vertices which contains an edge (`Laman`, `Sparse`).
* `Diagram.upper_bound`: if `τ ≥ 0` for the whole graph and `L ≤ 1`, the absolute value of the
  integral over an upper face `t_e = L` is at most a constant times `(√L)^τ`.
* `Diagram.anomaly_small`: at a fixed scale `L` the integral over the lower faces `t_e = ε` has the
  limit `Diagram.anomaly` for `ε → 0`. If the graph is not tight, this limit tends to zero for
  `L → 0`.
* `Diagram.critical_limit`: for a tight graph the integrand on an upper face, as a function of the
  ratios of the Schwinger times to `L`, has an integrable bound which does not depend on `L`. So if
  it converges at every point for `L → 0`, the integral over the face converges to the integral of
  the limit.
* `Series.selection`: in a finite linear combination of graphs only the tight ones contribute for
  `L → 0`.

At a fixed scale `L` proper subsets of the vertices contribute to `Diagram.anomaly` as well
(`DefectResidue.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical

variable {n m h t r s : ℕ}

/-- The number `τ` is nonnegative for every set of vertices which contains an edge. -/
def Sparse (D : Finset (Fin n)) (G : Graph n m) (h t r s : ℕ) : Prop :=
  ∀ A, 0 < (G.edgeList A).length → 0 ≤ tau D G A h t r s

/-- The number `τ` is zero for the whole graph and nonnegative for every set of vertices which
contains an edge. A connected graph with a vertex on the defect which has this property is tight
(`Diagram.Tight`). -/
def Laman (D : Finset (Fin n)) (G : Graph n m) (h t r s : ℕ) : Prop :=
  tau D G Finset.univ h t r s = 0 ∧ Sparse D G h t r s

namespace Diagram
variable (d : Diagram h t r s)

/-- The graph is tight. A graph as in `Diagram` is connected and has a vertex on the defect, so this
is the condition of `SPEC.md`, section 7, for graphs without defect edges. If the defect is smaller
than the bulk, an edge between two vertices on the defect is excluded, since `τ` is negative for its
two ends. -/
abbrev Tight := Laman d.D d.G h t r s

/-- The number `τ` of the whole graph. -/
def excess := tau d.D d.G Finset.univ h t r s

/-- If the product of the restricted propagators is not identically zero, the number `τ` of the
whole graph is nonnegative. -/
theorem excess_nonneg (hv : Survives d.D d.G h t r s) : 0 ≤ d.excess :=
  hv.sparse _ (by simp [edgeList])

/-- If `τ ≥ 0` for the whole graph, the exponent `rate` for the component without the differential
of the time of `e` is `τ + 1`. -/
theorem rate_face (e : Fin (d.m+1)) (he : 0 ≤ d.excess) :
    rate d.D d.G h t r s (Finset.univ.erase e) = d.excess.toNat + 1 := by
  simp only [rate,Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,excess] at *
  omega

/-- The integral over the upper face `t_e = L` of the cube `(0, L]^(m+1)` of the times. -/
def upper (e : Fin (d.m+1)) (L : ℝ) :=
  ∫ x in cube d.m L, d.upperDensity L e x

/-- The integral over an upper face is zero if the product of the restricted propagators is
identically zero. -/
theorem upper_zero (hv : ¬ Survives d.D d.G h t r s) (e : Fin (d.m+1)) {L : ℝ} (hL : 0 < L) :
    d.upper e L = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  let u := Fin.insertNth (α := fun _ => ℝ) e L x
  have hu : u ∈ posTimes (d.m+1) := insertNth_pos e hL fun i => (hx i (Set.mem_univ _)).1
  have hz (z : JointSpace d.n d.Dᶜ.card h t r s) :
      product d.D d.G h t r s 0 (ambient d.D (z,u)) = 0 :=
    by_contra fun hn => hv ⟨_,on_ambient d.D (z,u),hu,0,hn⟩
  change d.faceSign e * integratePos _ u = 0
  simp only [integratePos,componentDensity,hz,mul_zero,map_zero,integral_zero]

variable (hc : 0 < r+s)
include hc

/-- If `τ ≥ 0` for the whole graph, the component of the integrand with the differentials of all
times but that of `e` has the property `Sharp` with the exponent `τ + 1`. -/
theorem sharp_face (e : Fin (d.m+1)) (he : 0 ≤ d.excess) :
    Sharp (d.excess.toNat+1)
      (componentDensity d.D d.G h t r s d.q d.a (Finset.univ.erase e)) := by
  rw [← d.rate_face e he]
  exact component_sharp d.q d.connected d.marked hc _ d.test

/-- If `τ ≥ 0` for the whole graph, the absolute value of the integral over an upper face is at most
a constant times `(√L)^τ` for `L ≤ 1`. -/
theorem upper_bound (e : Fin (d.m+1)) (he : 0 ≤ d.excess) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 →
      ‖d.upper e L‖ ≤ C * Real.sqrt L ^ d.excess.toNat :=
  (d.sharp_face hc e he).flux_bound _ _

/-- For a tight graph the density on an upper face, as a function of the ratios `u` of the times to
`L`, has an integrable bound which does not depend on `L`. -/
theorem critical_bound (ht : d.Tight) (e : Fin (d.m+1)) :
    ∃ B : Times d.m → ℝ, IntegrableOn B (timeCube d.m) volume ∧
      ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ u ∈ timeCube d.m,
        ‖L ^ d.m • d.upperDensity L e (L • u)‖ ≤ B u := by
  have he : d.excess = 0 := ht.1
  simpa only [he,Int.toNat_zero,pow_zero,mul_one,upperDensity] using
    (d.sharp_face hc e he.ge).face_bound (d.faceSign e) e

/-- If the graph is not tight, the integral over an upper face tends to zero for `L → 0`. -/
theorem upper_small (hn : ¬ d.Tight) (e : Fin (d.m+1)) :
    Tendsto (d.upper e) (𝓝[>] 0) (𝓝 0) := by
  by_cases hv : Survives d.D d.G h t r s
  · have he := d.excess_nonneg hv
    have hp : 0 < d.excess := he.lt_of_ne fun h => hn ⟨h.symm,hv.sparse⟩
    exact (d.sharp_face hc e he).flux_small (by omega) _ _
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
      (d.upper_zero hv e hL).symm)

/-- **Graphs which are not tight do not contribute** for `L → 0`: the limit of the lower faces tends
to zero. -/
theorem anomaly_small (hn : ¬ d.Tight) : Tendsto d.anomaly (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ fun e _ => d.upper_small hc hn e).sub
    ((d.kinetic_converges hc).small.const_mul ((-1 : ℂ)^d.positionDegree))
  rw [Finset.sum_const_zero,mul_zero,sub_zero] at h
  exact h

/-- The density on the upper face `t_e = L` as a function of the ratios `u` of the other times to
`L`, with the Jacobian `L^m`. -/
def rescaled (e : Fin (d.m+1)) (L : ℝ) (u : Times d.m) :=
  L ^ d.m • d.upperDensity L e (L • u)

omit hc in
/-- The density `rescaled` is a measurable function of the ratios in the unit cube. -/
theorem rescaled_measurable (e : Fin (d.m+1)) {L : ℝ} (hL : 0 < L) :
    AEStronglyMeasurable (d.rescaled e L) (volume.restrict (timeCube d.m)) := by
  let ins := fun u : Times d.m => Fin.insertNth (α := fun _ => ℝ) e L (L • u)
  have hi : Continuous ins :=
    Continuous.finInsertNth (A := fun _ => ℝ) e continuous_const (continuous_const_smul L)
  have hp (u) (hu : u ∈ timeCube d.m) : ins u ∈ posTimes (d.m+1) :=
    insertNth_pos e hL fun j => mul_pos hL (hu j (Set.mem_univ j)).1
  have h : ContinuousOn (fun u => L ^ d.m • d.vector e (ins u)) (timeCube d.m) :=
    fun u hu => (((d.vector_diff e (hp u hu)).continuousAt.comp
      hi.continuousAt).const_smul (L ^ d.m)).continuousWithinAt
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_timeCube
  exact h.congr fun u hu => congrArg (fun z : ℂ => L ^ d.m • z) (d.vector_eq e (hp u hu)).symm

/-- **The limit for a tight graph.** If the density on an upper face, as a function of the ratios of
the times to `L`, converges at every point for `L → 0`, the limit is integrable, and its integral is
the limit of the integral over the face. -/
theorem critical_limit (ht : d.Tight) (e : Fin (d.m+1)) (p : Times d.m → ℂ)
    (hp : ∀ u ∈ timeCube d.m, Tendsto (fun L => d.rescaled e L u) (𝓝[>] 0) (𝓝 (p u))) :
    IntegrableOn p (timeCube d.m) ∧
      Tendsto (d.upper e) (𝓝[>] 0) (𝓝 (∫ u in timeCube d.m, p u)) := by
  obtain ⟨B,hi,h⟩ := d.critical_bound hc ht e
  have hm : ∀ᶠ L in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (d.rescaled e L) (volume.restrict (timeCube d.m)) :=
    eventually_nhdsWithin_of_forall fun _ hL => d.rescaled_measurable e hL
  have hb : ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume.restrict (timeCube d.m),
      ‖d.rescaled e L u‖ ≤ B u := by
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
    exact (ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall (h L hL.1 hL.2))
  constructor
  · refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu =>
      le_of_tendsto (hp u hu).norm ?_))
    · refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
        (f := fun L => d.rescaled e (if 0 < L then L else 1))
        (fun L => d.rescaled_measurable e (by split <;> positivity))
        ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall fun u hu => ?_))
      exact (hp u hu).congr' (eventually_nhdsWithin_of_forall fun L hL => by
        simp only [ite_eq_left (show 0 < L from hL)])
    · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
      exact h L hL.1 hL.2 u hu
  · refine Tendsto.congr' (f₁ := fun L => ∫ u in timeCube d.m, d.rescaled e L u) ?_
      (tendsto_integral_filter_of_dominated_convergence B hm hb hi
        ((ae_restrict_iff' measurableSet_timeCube).mpr (.of_forall hp)))
    refine eventually_nhdsWithin_of_forall fun L hL => ?_
    rw [upper,cube,setIntegral_cube_scale _ (show 0 < L from hL)]
    rfl

end Diagram

namespace Series
variable {M : Type} [AddCommGroup M] [Module ℂ M] (x : Series h t r s M)
  {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : M →ₗ[ℂ] N)

/-- The sum over the tight graphs of the limits `Diagram.anomaly` of their lower faces, with the
coefficients of the series. -/
def critical (L : ℝ) : M := eval (fun d => if d.Tight then d.anomaly L else 0) x

/-- For a finite linear combination of graphs the limit of the lower faces minus the sum `critical`
over the tight graphs tends to zero for `L → 0`, after any linear map `p` to a topological vector
space. -/
theorem selection (hc : 0 < r+s) :
    Tendsto (fun L => p (x.anomaly L - x.critical L)) (𝓝[>] 0) (𝓝 0) := by
  have he (f : Diagram h t r s → ℂ) : eval f x = ∑ d ∈ x.support, f d • x d := rfl
  simp only [anomaly,critical,he,map_sub,map_sum,map_smul,← Finset.sum_sub_distrib]
  rw [← Finset.sum_const_zero (s := x.support) (M := N)]
  apply tendsto_finsetSum
  intro d _
  by_cases ht : d.Tight
  · simp only [ite_eq_left ht,sub_self]
    exact tendsto_const_nhds
  · simpa only [ite_eq_right ht,zero_smul,sub_zero] using
      (d.anomaly_small hc ht).smul (tendsto_const_nhds (x := p (x d)))

end Series
end HTProof.Graph.Defect
end

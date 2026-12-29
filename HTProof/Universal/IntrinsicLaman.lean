module

public import HTProof.Universal.DefectScale
public import HTProof.Universal.IntrinsicBound
public import HTProof.Universal.IntrinsicStokes

/-!
# Only tight graphs contribute at small scales

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7), for graphs with vertices in the
bulk and on the defect.

The codimension of the defect is positive. The counting conditions of a tight graph are `Laman`: all
edges between vertices on the defect are defect edges, `τ(Γ) = 0`, and `τ(Γ[S]) ≥ 0` for all `S`
such that `Γ[S]` has an edge (`Sparse`). The file studies the upper faces `t_e = L` of the cube
`(0, L]` of the Schwinger times for `L → 0`.

* `Diagram.sparse_of_survives`: `Sparse` holds if the product of the propagators is not identically
  zero.
* `Diagram.upper_bound`: if `τ(Γ) ≥ 0`, the integral over an upper face is at most a constant times
  `√L ^ τ(Γ)` for `L ≤ 1`. If the product of the propagators is identically zero, it is zero
  (`Diagram.upper_zero`). So the upper faces of a graph which is not tight tend to zero, and so does
  its anomaly, the sum of the upper faces minus the term with the differential of the test form
  (`Diagram.anomaly_small`).
* `Diagram.critical_limit`: for a tight graph, if the integrand on an upper face has a limit at all
  fixed ratios of the times, then the integral over the face converges to the integral of this
  limit.
* `Series.selection`: in a finite sum of graphs only the tight ones contribute to the limit `L → 0`
  of the anomaly.

At a fixed scale `L` proper subgraphs contribute to the anomaly too (`IntrinsicResidue.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
open scoped Classical

variable {n m h t r s : ℕ}

/-- The exponent `τ(Γ[S])` is not negative for all sets `S` of vertices with an edge between them.
Here `D` is the set of the vertices on the defect and `E` the set of the defect edges. -/
def Sparse (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (h t r s : ℕ) : Prop :=
  ∀ A, 0 < (G.edgeList A).length → 0 ≤ tau D G E A h t r s

/-- **The counting conditions of a tight graph** in section 7 of `SPEC.md`: `τ(Γ) = 0`, every edge
between two vertices on the defect is a defect edge, and `τ(Γ[S]) ≥ 0` for all `S` such that `Γ[S]`
has an edge. That the graph is connected and has a vertex on the defect is assumed separately. -/
def Laman (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (h t r s : ℕ) : Prop :=
  tau D G E Finset.univ h t r s = 0 ∧ E = G.edgeSet D ∧ Sparse D G E h t r s

namespace Diagram
variable (d : Diagram h t r s)

/-- The product of the propagators of the graph is not identically zero: it is different from zero
for some positions with the vertices in `D` on the defect, some positive times and some shifts. -/
def Survives := ∃ q : X d.n (d.m+1) h t r s, On d.D q ∧
  (∀ e, 0 < q.2 e) ∧ ∃ z, product d.D d.G d.E h t r s z q ≠ 0

/-- The counting conditions of a tight graph, for a diagram. A diagram is connected and has vertices
on the defect and in the bulk. -/
abbrev Tight := Laman d.D d.G d.E h t r s

/-- The exponent `τ(Γ)` of the whole graph. -/
def excess := tau d.D d.G d.E Finset.univ h t r s

/-- If the product of the propagators is not identically zero, then `τ(Γ[S]) ≥ 0` for all `S` such
that `Γ[S]` has an edge. This is statement U3 for graphs with bulk and defect edges. -/
theorem sparse_of_survives (hv : d.Survives) : Sparse d.D d.G d.E h t r s := by
  obtain ⟨_,hq,hp,z,hn⟩ := hv
  exact sparse d.D d.G d.E hp z hq hn

/-- If the product of the propagators is not identically zero, then `τ(Γ) ≥ 0`. -/
theorem excess_nonneg (hv : d.Survives) : 0 ≤ d.excess :=
  d.sparse_of_survives hv _ (by simp [edgeList])

/-- On an upper face one time differential is missing. If `τ(Γ) ≥ 0`, the number `rate` in the bound
`Sharp` is `τ(Γ) + 1` there. -/
theorem rate_face (e : Fin (d.m+1)) (he : 0 ≤ d.excess) :
    rate d.D d.G d.E h t r s (Finset.univ.erase e) = d.excess.toNat + 1 := by
  simp only [rate,Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,excess] at *
  omega

/-- The integral over the upper face `t_e = L` of the cube `(0, L]` of the times, with the sign of
the face. -/
def upper (e : Fin (d.m+1)) (L : ℝ) :=
  ∫ x in cube d.m L, d.upperDensity L e x

/-- If the product of the propagators is identically zero, the integrals over the upper faces are
zero. -/
theorem upper_zero (hv : ¬ d.Survives) (e : Fin (d.m+1)) {L : ℝ} (hL : 0 < L) :
    d.upper e L = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  let u := Fin.insertNth (α := fun _ => ℝ) e L x
  have hu : u ∈ posTimes (d.m+1) := insertNth_pos e hL fun i => (hx i (Set.mem_univ _)).1
  have hz (z : JointSpace d.n d.Dᶜ.card h t r s) :
      product d.D d.G d.E h t r s 0 (ambient d.D (z,u)) = 0 :=
    by_contra fun hn => hv ⟨_,on_ambient d.D (z,u),hu,0,hn⟩
  change d.faceSign e * integratePos _ u = 0
  simp only [integratePos,Intrinsic.density,hz,mul_zero,map_zero,integral_zero]

variable (hc : 0 < r+s)
include hc

/-- The density on an upper face satisfies the bound `Sharp`, with the exponent `τ(Γ) + 1` at the
largest time. -/
theorem sharp_face (e : Fin (d.m+1)) (he : 0 ≤ d.excess) :
    Sharp (d.excess.toNat+1)
      (Intrinsic.density d.D d.G d.E h t r s d.q d.a (Finset.univ.erase e)) := by
  rw [← d.rate_face e he]
  exact test_sharp d.connected d.marked d.unmarked d.allowed hc d.q d.test _

/-- **The integral over an upper face is at most `C √L ^ τ(Γ)`** for `0 < L ≤ 1`, if `τ(Γ) ≥ 0`. -/
theorem upper_bound (e : Fin (d.m+1)) (he : 0 ≤ d.excess) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 →
      ‖d.upper e L‖ ≤ C * Real.sqrt L ^ d.excess.toNat :=
  (d.sharp_face hc e he).flux_bound _ _

/-- For a tight graph the density on an upper face at the times `L u`, multiplied by the Jacobian
`L^m`, is bounded by one integrable function of `u` in the unit cube, for all `0 < L ≤ 1`. -/
theorem critical_bound (ht : d.Tight) (e : Fin (d.m+1)) :
    ∃ B : Times d.m → ℝ, IntegrableOn B (timeCube d.m) volume ∧
      ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ u ∈ timeCube d.m,
        ‖L ^ d.m • d.upperDensity L e (L • u)‖ ≤ B u := by
  have he : d.excess = 0 := ht.1
  simpa only [he,Int.toNat_zero,pow_zero,mul_one,upperDensity] using
    (d.sharp_face hc e he.ge).face_bound (d.faceSign e) e

/-- If the graph is not tight, the integrals over the upper faces tend to zero for `L → 0`. -/
theorem upper_small (hn : ¬ d.Tight) (e : Fin (d.m+1)) :
    Tendsto (d.upper e) (𝓝[>] 0) (𝓝 0) := by
  by_cases hv : d.Survives
  · have he := d.excess_nonneg hv
    have hm : d.E = d.G.edgeSet d.D := by
      obtain ⟨_,hq,hp,z,hz⟩ := hv
      exact Intrinsic.selection d.D d.G hq hp hc z d.allowed hz
    have hp : 0 < d.excess := he.lt_of_ne fun h => hn ⟨h.symm,hm,d.sparse_of_survives hv⟩
    exact (d.sharp_face hc e he).flux_small (by omega) _ _
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hL =>
      (d.upper_zero hv e hL).symm)

/-- **The anomaly of a graph which is not tight tends to zero** for `L → 0`. -/
theorem anomaly_small (hn : ¬ d.Tight) : Tendsto d.anomaly (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ fun e _ => d.upper_small hc hn e).sub
    ((d.kinetic_converges hc).small.const_mul ((-1 : ℂ)^d.positionDegree))
  rw [Finset.sum_const_zero,mul_zero,sub_zero] at h
  exact h

/-- The density on the upper face `t_e = L` at the times `L u` of the other edges, multiplied by the
Jacobian `L^m`. -/
def rescaled (e : Fin (d.m+1)) (L : ℝ) (u : Times d.m) :=
  L ^ d.m • d.upperDensity L e (L • u)

omit hc in
/-- The rescaled density is measurable on the unit cube. -/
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

/-- **The limit of an upper face of a tight graph.** If the rescaled density converges for `L → 0`
at every point `u` of the unit cube, then the limit is integrable, and the integrals over the upper
face converge to its integral. -/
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

/-- The anomaly of the tight graphs in a finite sum of graphs with coefficients in a vector
space. -/
def critical (L : ℝ) : M := eval (fun d => if d.Tight then d.anomaly L else 0) x

/-- **Only tight graphs contribute for `L → 0`.** The anomaly of a finite sum of graphs differs from
that of its tight graphs by a term which tends to zero, after every linear map `p` of the
coefficients to a topological vector space. -/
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
end HTProof.Graph.Defect.Intrinsic
end

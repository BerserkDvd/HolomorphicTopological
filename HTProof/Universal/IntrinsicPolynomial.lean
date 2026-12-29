module

public import HTProof.Universal.IntrinsicTop
public import HTProof.Universal.DefectPolynomial

/-!
# The contribution of the whole graph as a polynomial in the momenta

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `probeFlux` be the integral of a graph with the test form `a` over all positions and over the
upper faces of the cube `(0, L]` of the Schwinger times, as a function of `L`, and `localValue` its
limit for `L → 0`. This is the contribution of the whole graph to the limit of the lower faces. Let
the graph be connected, with vertices on the defect and in the bulk, and let the codimension of the
defect be positive.

* `local_marked`: the limit exists. It is a finite linear combination of integrals over the defect
  of holomorphic derivatives of the coefficients of the test form, with all vertices at the same
  point (`jetSpan`).
* `local_scalar`: the limit depends only on the scalar part `Probe.scalar` of the test form. This is
  the coefficient of the volume form of the defect, after the differentials of the positions of all
  vertices are identified.
* `mixedPoly`, `local_polynomial`: there is a polynomial in the momenta of the vertices whose action
  on every test form is the limit. It is zero unless the graph is tight (`poly_zero`), and it
  contains no normal momentum of a vertex on the defect (`poly_allowed`).

The polynomial is chosen by the existence theorem `exists_polynomial`. Its action is computed by a
convergent integral in `IntrinsicWeight.lean`. The contributions of proper subgraphs are treated in
`IntrinsicAllCuts.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n m k h t r s : ℕ}
namespace Diagram
variable (d : Diagram h t r s)

/-- The integral over the upper faces of the cube `(0, a]`, written with the ratios of the times, is
the sum over the edges of the integrals over the faces. -/
theorem radial_upper {a : ℝ} (ha : 0 < a) :
    rimFlux d.vector a = ∑ e, ∫ x in cube d.m a, d.upperDensity a e x := by
  rw [rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cube,setIntegral_cube_scale _ ha]
  apply setIntegral_congr_fun measurableSet_timeCube
  intro u hu
  dsimp only
  have hv : Fin.insertNth (α := fun _ => ℝ) e a (a • u) ∈ posTimes (d.m+1) :=
    insertNth_pos e ha fun i => mul_pos ha (hu i (Set.mem_univ _)).1
  rw [d.vector_eq e hv,
    Complex.real_smul,Complex.ofReal_pow]
  rfl

/-- The integral over the upper faces of the cube converges, for the scale to zero, to the
contribution `collision` of the whole graph. -/
theorem radial_limit (hc : 0 < r+s) :
    Tendsto (rimFlux d.vector) (𝓝[>] 0) (𝓝 d.collision) := by
  have ht := (d.collapse hc).add
    (((d.kinetic_converges hc).small.const_mul ((-1 : ℂ)^d.positionDegree)))
  rw [mul_zero,add_zero] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  rw [anomaly,sub_add_cancel,d.radial_upper ha]

end Diagram

section Local
variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (u : Fin k → Fin m × Fin (h+r))

/-- The integral of the graph with the test form `a` over all positions and over the upper faces of
the cube of the times, as a function of the scale. The sign is `(-1)^N` for the number `N` of the
position directions. -/
def probeFlux (a : Probe n h t r s) :=
  rimFlux (fun i ν => (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) * flow D G E u a.a i ν)

/-- **The contribution of the whole graph** to the limit of the boundary terms, as a function of the
test form: the limit of `probeFlux` for the scale to zero. -/
def localValue (a : Probe n h t r s) :=
  limUnder (𝓝[>] (0 : ℝ)) (probeFlux D G E u a)

namespace Diagram
variable (d : Diagram h t r s)

/-- For a diagram `localValue` is the contribution `collision` of the whole graph, with the test
form `a` in place of its own. -/
theorem localValue_eq (hc : 0 < r+s) (a : Probe d.n h t r s) :
    localValue d.D d.G d.E d.q a = (d.retest a).collision :=
  ((d.retest a).radial_limit hc).limUnder_eq

end Diagram

/-- For a connected graph with vertices on the defect and in the bulk the limit `localValue` exists
for every test form. It is a finite linear combination of integrals over the defect of holomorphic
derivatives of the coefficients of the test form, with all vertices at the same point. -/
theorem local_marked (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) :
    localValue D G E u (h := h) (t := t) (r := r) (s := s) ∈ jetSpan D h t r s ∧
      ∀ b : Probe n h t r s, Tendsto (probeFlux D G E u b) (𝓝[>] 0) (𝓝 (localValue D G E u b)) := by
  cases m with
  | zero =>
    have he : localValue D G E u (h := h) (t := t) (r := r) (s := s) = 0 := by
      funext a
      exact (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).limUnder_eq
    rw [he]
    exact ⟨Submodule.zero_mem _,fun _ => tendsto_const_nhds⟩
  | succ m =>
    let i := hd.choose
    have hz := scalar_test (H := h+r) (T := t+s) _ (Enveloped.zero (g := 1)) i isCompact_empty
      (fun _ _ => rfl) 0
    let d : Diagram h t r s := ⟨n,m,k,D,hd,hu,G,hg,E,had,_,hz,u⟩
    have he : localValue D G E u (h := h) (t := t) (r := r) (s := s) =
        fun a => (d.retest a).collision := funext (d.localValue_eq hc)
    rw [he]
    exact ⟨d.collision_local hc,fun b => (d.retest b).radial_limit hc⟩

end Local

variable {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)} {v : Fin n}
variable (u : Fin k → Fin m × Fin (h+r))

/-- If `τ(Γ) = 0` and the vertex `v` is on the defect, the flux through the face of an edge does not
change if the test form is replaced by its scalar part times the volume along the defect at `v`. -/
theorem flow_scalar (had : E ⊆ G.edgeSet D) (hv : v ∈ D) (ht : tau D G E Finset.univ h t r s = 0)
    (a : Probe n h t r s) (e : Fin m) {τ : Times m} (hp : ∀ i, 0 < τ i) :
    flow D G E u a.a e τ = flow D G E u (a.scalarize v).a e τ := by
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace had _ _ _ hp,field_trace had _ _ _ hp,
    trace_scalar (p := ambient D (z,τ)) hv ht e hp (a.a _)]
  simp only [Probe.scalarize,Probe.scalar,map_smul,smul_eq_mul]

/-- The limit `localValue` does not change if the test form is replaced by its scalar part times the
volume along the defect at a vertex `v` on the defect. -/
theorem local_scalar (hg : G.Connected) (hv : v ∈ D) (hu : Dᶜ.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)
    (a : Probe n h t r s) :
    localValue D G E u a = localValue D G E u (a.scalarize v) := by
  cases m with
  | zero => rfl
  | succ m =>
    by_cases ht : tau D G E Finset.univ h t r s = 0
    · have ha := (local_marked D G E u (h := h) (t := t) hg ⟨v,hv⟩ hu had hc).2
      refine tendsto_nhds_unique (ha a) ((ha (a.scalarize v)).congr'
        (eventually_nhdsWithin_of_forall fun L hL => ?_))
      have hl : 0 < L := hL
      rw [probeFlux,probeFlux,rimFlux,rimFlux]
      refine Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_timeCube ?_
      intro y hy
      have hp := insertNth_pos e hl (t' := L • y)
        (fun i => mul_pos hl (hy i (Set.mem_univ i)).1)
      dsimp only
      rw [flow_scalar u had hv ht a e hp]
    · let d : Diagram h t r s := ⟨n,m,k,D,⟨v,hv⟩,hu,G,hg,E,had,_,a.test,u⟩
      change localValue d.D d.G d.E d.q a = localValue d.D d.G d.E d.q (a.scalarize v)
      rw [d.localValue_eq hc,d.localValue_eq hc,(d.retest a).collision_zero hc (fun h => ht h.1),
        (d.retest (a.scalarize v)).collision_zero hc (fun h => ht h.1)]

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (u : Fin k → Fin m × Fin (h+r))

/-- **The contribution of the whole graph is given by a polynomial in the momenta**, the same for
all test forms. It contains no normal momentum of a vertex on the defect, and it is zero if the
graph is not tight. -/
theorem exists_polynomial (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) :
    ∃ P ∈ allowedSpan D h r, (¬ Laman D G E h t r s → P = 0) ∧
      ∀ a : Probe n h t r s, localValue D G E u a = action a P := by
  by_cases ht : Laman D G E h t r s
  · obtain ⟨v,hv⟩ := hd
    obtain ⟨P,hP,hp⟩ := polynomial_of_span
      (local_marked D G E u (h := h) (t := t) hg ⟨v,hv⟩ hu had hc).1 v
    exact ⟨P,hP,fun h => (h ht).elim,fun a => (local_scalar u hg hv hu had hc a).trans (hp a)⟩
  · refine ⟨0,Submodule.zero_mem _,fun _ => rfl,fun a => ?_⟩
    rw [map_zero]
    cases m with
    | zero => exact (tendsto_const_nhds (x := (0 : ℂ)) (f :=
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)))).limUnder_eq
    | succ m =>
      let d : Diagram h t r s := ⟨n,m,k,D,hd,hu,G,hg,E,had,_,a.test,u⟩
      exact (d.localValue_eq hc a).trans ((d.retest a).collision_zero hc ht)

/-- A polynomial in the momenta of the vertices whose action on the test forms is the contribution
of the whole graph. It is chosen by `exists_polynomial`. Only its action is determined, since total
derivatives along the defect have the integral zero. -/
def mixedPoly (t : ℕ) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s) :
    Momenta n h r :=
  (exists_polynomial D G E u (t := t) hg hd hu had hc).choose

variable (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (had : E ⊆ G.edgeSet D) (hc : 0 < r+s)

/-- The polynomial `mixedPoly` contains no normal momentum of a vertex on the defect. -/
theorem poly_allowed :
    mixedPoly D G E u t hg hd hu had hc ∈ allowedSpan D h r :=
  (exists_polynomial D G E u (t := t) hg hd hu had hc).choose_spec.1

/-- The polynomial `mixedPoly` is zero if the graph is not tight. -/
theorem poly_zero (ht : ¬ Laman D G E h t r s) :
    mixedPoly D G E u t hg hd hu had hc = 0 :=
  (exists_polynomial D G E u (t := t) hg hd hu had hc).choose_spec.2.1 ht

/-- **The contribution of the whole graph is the action of `mixedPoly`** on the test form. -/
theorem local_polynomial (a : Probe n h t r s) :
    localValue D G E u a = action a (mixedPoly D G E u t hg hd hu had hc) :=
  (exists_polynomial D G E u (t := t) hg hd hu had hc).choose_spec.2.2 a

/-- The contribution of the whole graph of a diagram is the action of `mixedPoly` on its test
form. -/
theorem Diagram.collision_polynomial (d : Diagram h t r s) (hc : 0 < r+s) :
    d.collision = action (⟨d.a,d.test⟩ : Probe d.n h t r s)
      (mixedPoly d.D d.G d.E d.q t d.connected d.marked d.unmarked d.allowed hc) := by
  rw [← local_polynomial,d.localValue_eq hc]
  rfl

end HTProof.Graph.Defect.Intrinsic
end

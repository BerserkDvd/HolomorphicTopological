module

public import HTProof.Universal.DefectOrbitFlow

/-!
# The limit in which the vertices of a set with `τ = 0` collide

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The flux of a graph `Γ` in the
direction of the Schwinger time `t_e` of an edge `e` is the integral over the positions with the
differential `dt_e` inserted (`flow`). For a test form `a` let `probeFlux` be the function of `L`
which is the integral of the flux over the upper faces of the cube `(0, L]^m` of the times. (A test
form is called a *probe* in the names of the declarations.) Its limit for `L → 0` is `localValue`.
This is the term of the whole graph in U8(d) (`Diagram.localValue_eq`).

* `local_marked`: for a connected graph with a vertex on the defect the limit exists. As a
  functional of `a` it is a finite linear combination of integrals over the defect of holomorphic
  derivatives of the coefficients of `a` (`jetSpan`).
* `Diagram.fixed_probe`: let `C` be a nonempty set of vertices with `τ(Γ[C]) = 0`, and fix positive
  times of the edges outside `C`, that is, of those which do not have both ends in `C`. The integral
  of the flux over the upper faces of the cube of the times of the edges in `C` is then `probeFlux`
  of the graph induced on `C`, for some test form and up to the factor `Diagram.relativeFactor`. The
  test form is the same at all scales.
* `Diagram.marked_insertion`: so this integral has a limit for small times of the edges in `C`, if
  `C` satisfies `Diagram.Cluster` and contains a vertex on the defect. The limit is the same factor
  times `localValue` of the induced graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r))

/-- The integral of the flux of a graph with the test form `a` over the upper faces of the cube
`(0, L]^m` of the times, as a function of `L`. The sign is that of moving the differential of a time
past the differentials of the positions. -/
def probeFlux (a : Probe n h t r s) :=
  rimFlux (fun i ν => (-1 : ℂ)^((h+t)*n + (r+s)*Dᶜ.card) * flow D G u a.a i ν)

/-- The limit of `probeFlux` for `L → 0`: the contribution of the collision of all vertices of the
graph. -/
def localValue (a : Probe n h t r s) :=
  limUnder (𝓝[>] (0 : ℝ)) (probeFlux D G u a)

namespace Diagram
variable (d : Diagram h t r s) (C : Finset (Fin d.n))

/-- For a graph as in `Diagram` the limit `localValue` is `Diagram.collision` with the test form
`a`. -/
theorem localValue_eq (hc : 0 < r+s) (a : Probe d.n h t r s) :
    localValue d.D d.G d.q a = (d.retest a).collision :=
  ((d.retest a).radial_limit hc).limUnder_eq

/-- The factor between the flux of a graph and that of the graph induced on `C`: the quotient of the
powers of `π` in the volumes of the positions, with the signs from the numbers of the differentials
of the positions. -/
def relativeFactor :=
  ((-1 : ℂ)^d.positionDegree * (normalization d.D h r / normalization (innerMarks d.D C) h r)) *
    (-1 : ℂ)^((h+t)*C.card + (r+s)*(innerMarks d.D C)ᶜ.card)

/-- Suppose that at the times `τ` of the edges outside `C` the flux of the graph in the direction of
every edge in `C` is that of the induced graph with the test form `b`, up to the quotient of the
powers of `π`. Then the integral over the upper faces of the cube of the times of the edges in `C`
is `probeFlux` of the induced graph, up to the factor `relativeFactor`. -/
theorem fixed_of_flow (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    (b : Probe C.card h t r s)
    (hb : ∀ ν : Times (d.m+1), (∀ e, 0 < ν e) →
      (∀ j : ↥(d.G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (d.G.edgeSet C).card,
      flow d.D d.G d.q d.a (d.G.innerEdge C i) ν =
        normalization d.D h r / normalization (innerMarks d.D C) h r *
        flow (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b.a i
          (fun l => ν (d.G.innerEdge C l))) :
    ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  intro a ha
  rw [probeFlux,rimFlux_mul,← mul_assoc,relativeFactor,mul_assoc _ ((-1 : ℂ)^_) ((-1 : ℂ)^_),
    ← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  exact radial_inner (d.G.innerEdge C).toEquiv d.vector _ _ hτ
    (fun ν hp he i => (congrArg _ (hb ν hp he i)).trans (mul_assoc _ _ _).symm) ha

/-- **Reduction to the induced graph.** Let `C` be a nonempty set of vertices with `τ(Γ[C]) = 0`,
and fix positive times `τ` of the edges outside `C`. There is a test form `b`, the same at all
scales `a`, such that the integral of the flux over the upper faces of the cube `(0, a]` of the
times of the edges in `C` is `probeFlux` of the graph induced on `C`, up to the factor
`relativeFactor`. -/
theorem fixed_probe (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ b : Probe C.card h t r s, ∀ a : ℝ, 0 < a →
      d.fixed (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  obtain ⟨b,hb⟩ := compact_flow d.D d.G d.q C d.a d.connected d.test ht hn τ hτ
  exact ⟨b,d.fixed_of_flow C τ hτ b hb⟩

end Diagram

/-- For a connected graph with a vertex on the defect the limit `localValue` exists for every test
form. As a functional of the test form it is a finite linear combination of integrals over the
defect of holomorphic derivatives of the coefficients. -/
theorem local_marked (hg : G.Connected) (hd : D.Nonempty) (hc : 0 < r+s) :
    localValue D G u (h := h) (t := t) (r := r) (s := s) ∈ jetSpan D h t r s ∧
      ∀ b : Probe n h t r s, Tendsto (probeFlux D G u b) (𝓝[>] 0) (𝓝 (localValue D G u b)) := by
  cases m with
  | zero =>
    have he : localValue D G u (h := h) (t := t) (r := r) (s := s) = 0 := by
      funext a
      exact (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).limUnder_eq
    rw [he]
    exact ⟨Submodule.zero_mem _,fun _ => tendsto_const_nhds⟩
  | succ m =>
    let i := hd.choose
    have hz := scalar_test (H := h+r) (T := t+s) _ (Enveloped.zero (g := 1)) i isCompact_empty
      (fun _ _ => rfl) 0
    let d : Diagram h t r s := ⟨n,m,k,D,hd,G,hg,_,hz,u⟩
    have he : localValue D G u (h := h) (t := t) (r := r) (s := s) =
        fun a => (d.retest a).collision := funext (d.localValue_eq hc)
    rw [he]
    exact ⟨d.collision_local hc,fun b => (d.retest b).radial_limit hc⟩

namespace Diagram
variable (d : Diagram h t r s) {C : Finset (Fin d.n)}

/-- **The collision of a set `C` which contains a vertex on the defect.** Let `C` satisfy the
condition `Diagram.Cluster`. At fixed positive times of the other edges the limit for small times of
the edges in `C` is, up to the factor `relativeFactor`, the functional `localValue` of the induced
graph at a test form. -/
theorem marked_insertion (hc : 0 < r+s) (ha : d.Cluster C) (hm : (C ∩ d.D).Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    let M := innerMarks d.D C
    let F := localValue M (d.G.induced C) (d.G.innerWord C d.q).get
      (h := h) (t := t) (r := r) (s := s)
    F ∈ jetSpan M h t r s ∧ ∃ b : Probe C.card h t r s,
      Tendsto (d.fixed (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (d.relativeFactor C * F b)) := by
  obtain ⟨b,hb⟩ := d.fixed_probe C ha.tight (hm.mono Finset.inter_subset_left) τ hτ
  obtain ⟨hl,ht⟩ := local_marked _ _ (d.G.innerWord C d.q).get (h := h) (t := t)
    (r := r) (s := s) (d.cluster_inner ha).1 (innerMarks_nonempty.mpr hm) hc
  exact ⟨hl,b,((ht b).const_mul _).congr' (eventually_nhdsWithin_of_forall
    fun a ha => (hb a ha).symm)⟩

end Diagram
end HTProof.Graph.Defect
end

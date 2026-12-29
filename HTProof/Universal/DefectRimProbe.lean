module

public import HTProof.Universal.DefectBulkLimit
public import HTProof.Universal.DefectRimOrbit

/-!
# The collision of a set of vertices in a graph with a marked edge

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). The differentials of two Schwinger
times are inserted into the integrand of a graph `Γ`, that of a marked edge `ω` and that of another
edge. The integral over the positions is the flux `vector` in the direction of the time of the
second edge. The statements are those of `DefectInducedLimit.lean` and `DefectInsertion.lean` for
this flux.

Let `C` be a nonempty set of vertices with `τ(Γ[C]) = 0`, and fix positive times of the edges
outside `C`, that is, of those which do not have both ends in `C`. The integral `fixed` of the flux
over the upper faces of the cube `(0, a]` of the times of the edges in `C` is `probeFlux` of the
graph induced on `C`, for some test form and up to the factor `relativeFactor` (`fixed_probe`). So
it has a limit for `a → 0`, if the induced graph is connected (`insertion_limit`). The limit is the
function `insertion` of the times of the edges outside `C`.

These limits occur in Stokes' theorem on the faces of the box of times where the time of `ω` is
fixed. This theorem gives the quadratic identity of `DefectCornerIdentity.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {h t r s : ℕ} (d : Diagram h t r s) (ω : Fin (d.m+1))
  (C : Finset (Fin d.n))

/-- The flux of the integrand with the marked edge `ω` in the direction of the time of `e`, with the
sign of moving the differential of a time past those of the positions. -/
def vector (e : Fin (d.m+1)) (u : Times (d.m+1)) :=
  (-1 : ℂ)^d.positionDegree * Second.flow ω d.D d.G d.q d.a e u

/-- The integral of the flux `vector` over the upper faces of the cube `(0, a]^S` of the times of
the edges in `S`, at the times `τ` of the other edges. -/
def fixed (S : Finset (Fin (d.m+1))) (τ : ↥(Sᶜ) → ℝ) (a : ℝ) : ℂ :=
  ∑ e : ↥S, ∫ u in BoxTrace.cube (↥(S.erase e.val)) 1,
    (a : ℂ) ^ (S.card-1) * vector d ω e.val (collisionTimes e a τ u)

/-- If at the times `τ` of the edges outside `C` the flux in the direction of every edge in `C` is
that of the induced graph with the test form `b`, up to the quotient of the powers of `π`, then
`fixed` is `probeFlux` of the induced graph up to the factor `relativeFactor`. -/
theorem fixed_of_flow (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    (b : Probe C.card h t r s)
    (hb : ∀ ν : Times (d.m+1), (∀ e, 0 < ν e) →
      (∀ j : ↥(d.G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (d.G.edgeSet C).card,
      Second.flow ω d.D d.G d.q d.a (d.G.innerEdge C i) ν =
        normalization d.D h r / normalization (innerMarks d.D C) h r *
        flow (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b.a i
          (fun l => ν (d.G.innerEdge C l))) :
    ∀ a : ℝ, 0 < a →
      fixed d ω (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  intro a ha
  rw [probeFlux,rimFlux_mul,← mul_assoc,Diagram.relativeFactor,
    mul_assoc _ ((-1 : ℂ)^_) ((-1 : ℂ)^_),← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  exact radial_inner (d.G.innerEdge C).toEquiv (vector d ω) _ _ hτ
    (fun ν hp he i => (congrArg _ (hb ν hp he i)).trans (mul_assoc _ _ _).symm) ha

/-- Let `C` be a nonempty set of vertices with `τ(Γ[C]) = 0`, and fix positive times `τ` of the
edges outside `C`. There is a test form `b`, the same at all scales `a`, such that `fixed` is
`probeFlux` of the graph induced on `C`, up to the factor `relativeFactor`. -/
theorem fixed_probe (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ b : Probe C.card h t r s, ∀ a : ℝ, 0 < a →
      fixed d ω (d.G.edgeSet C) τ a = d.relativeFactor C *
        probeFlux (innerMarks d.D C) (d.G.induced C) (d.G.innerWord C d.q).get b a := by
  obtain ⟨b,hb⟩ := compact_flow ω d.D d.G d.q C d.a d.connected d.test ht hn τ hτ
  exact ⟨b,fixed_of_flow d ω C τ hτ b hb⟩

/-- The contribution of the collision of the vertices in `C` with the marked edge `ω`, as a function
of the times of the edges outside `C`: the factor `relativeFactor` times `localValue` of the induced
graph for a test form as in `fixed_probe`. The function is defined to be zero unless `C` is not
empty, `τ(Γ[C]) = 0`, and all times are positive. -/
def insertion (C : Finset (Fin d.n)) : Density (d.G.edgeSet C) := fun τ =>
  if H : tau d.D d.G C h t r s = 0 ∧ C.Nonempty ∧ ∀ i, 0 < τ i then
    d.relativeFactor C * localValue (innerMarks d.D C) (d.G.induced C)
      (d.G.innerWord C d.q).get (fixed_probe d ω C H.1 H.2.1 τ H.2.2).choose
  else 0

variable (hc : 0 < r+s)
include hc

/-- At fixed positive times `τ` of the edges outside `C`, the integral `fixed` tends to
`insertion d ω C τ` for `a → 0`. -/
theorem insertion_limit (ht : tau d.D d.G C h t r s = 0) (hn : C.Nonempty)
    (hg : (d.G.induced C).Connected) (τ : ↥(d.G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    Tendsto (fixed d ω (d.G.edgeSet C) τ) (𝓝[>] 0) (𝓝 (insertion d ω C τ)) := by
  have hh := fixed_probe d ω C ht hn τ hτ
  rw [insertion,dite_eq_left ⟨ht,hn,hτ⟩]
  exact ((probe_limit _ _ _ hh.choose hg hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh.choose_spec a ha).symm)


end HTProof.Graph.Defect.Rim
end

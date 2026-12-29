module

public import HTProof.Universal.IntrinsicCanonical
public import HTProof.Universal.IntrinsicOrientation

/-!
# The contribution of a subgraph as an operator on a contracted form

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `B` be a set of vertices of
a graph with defect edges, with a connected induced graph and `τ(G[B]) = 0`, and fix positive times
of the other edges. The defect has positive dimension and is smaller than the bulk. In the test form
times the propagators outside `G[B]` the differentials of the positions of the vertices in `B` are
identified, but not the positions. The top coefficient of the result is a function `cutScalar` of
all positions. A polynomial in the momenta of the vertices in `B` acts on it by holomorphic
derivatives in their positions. Then these positions are set equal, and the function is integrated
(`cutAction`).

* `exterior_cut`: the test form times the propagators outside `G[B]`, evaluated at the volume form
  `relativeVolume`, is `cutScalar` up to the sign `cutSign`.
* `oriented_marked`, `oriented_bulk`: the contribution of `B` to the limit of the lower faces is the
  action of a polynomial of `G[B]` on `cutScalar`, with the sign `insertionOrientation` and
  constants. The polynomial is `markedPoly` if a vertex of `B` is on the defect, and `bulkPoly`
  otherwise.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n))

open MeasureTheory
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)

/-- The top coefficient of the test form times the propagators outside `G[C]`, after the
differentials of the positions of the vertices in `C` have been identified, as a function of the
positions `x` of all vertices. The edges outside `G[C]` have the times `τ`. -/
def cutScalar (x : Positions n (h+r) (t+s)) :=
  let q := (x,frozen (G.edgeSet C) τ)
  outsideShift G C u q *
    coeff Finset.univ (pullForm (outerMarks D C) (G.edgeSet C)ᶜ.card h t r s
      (partialPull (collapse C) (a x)) * cutPull D G C h t r s (outside D G E C q))

/-- The action of a polynomial in the momenta of the vertices in `C` on `cutScalar`: the variables
are holomorphic derivatives in the positions of these vertices, which are then set equal, and the
result is integrated over the positions with the normalization of the contracted graph. -/
def cutAction (μ : Measure W) : Module.Dual ℂ (Momenta C.card h r) :=
  normalization (outerMarks D C) h r • placedAction D C (cutScalar D G E C u a τ) O μ

/-- The test form times the propagators outside `G[C]`, evaluated at the volume form of the relative
positions, is `cutScalar` up to the sign `cutSign`. -/
theorem exterior_cut :
    exteriorScalar D G E C u a (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ =
      cutSign D G E C h t r s • cutScalar D G E C u a τ := by
  funext x
  rw [exteriorScalar,cut_external D G E C u _,mul_assoc]
  rfl

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

/-- The constants and signs before and after the contraction: if `τ(G[B]) = 0`, the factor
`relativeFactor` times the sign `cutSign` is the sign `insertionOrientation` times the normalization
of the contracted graph, divided by the power of `π` in the normalization of the contracted
vertex. -/
theorem cut_factor (ht : tau d.D d.G d.E B h t r s = 0) :
    d.relativeFactor B * cutSign d.D d.G d.E B h t r s =
      insertionOrientation d.D d.G d.E B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        normalization (outerMarks d.D B) h r := by
  rw [relativeFactor,normalization_cut,← orientation_eq d.D d.G d.E B ht,pow_add,
    positionDegree,totalWidth,totalWidth]
  ring

/-- The two actions of a polynomial, before and after the contraction, agree up to constants and
signs: on the test form times the propagators outside `G[B]`, evaluated at the volume form of the
relative positions, and on `cutScalar`. -/
theorem cut_action (ht : tau d.D d.G d.E B h t r s = 0)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ)
    (A : Orbit (innerMarks d.D B) h t r s W) (μ : Measure W) (P : Momenta B.card h r) :
    d.relativeFactor B *
      exteriorAction d.D d.G d.E B d.q d.a
        (relativeVolume (innerMarks d.D B) (d.G.edgeSet B).card h t r s) ν A μ P =
      insertionOrientation d.D d.G d.E B h t r s * (vertexFactor (rootH d.D B h r))⁻¹ *
        cutAction d.D d.G d.E B d.q d.a ν A μ P := by
  rw [exteriorAction,exterior_cut,placedAction_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,
    cut_factor d B ht,cutAction,LinearMap.smul_apply,smul_eq_mul,mul_assoc]

/-- **The contribution of a set `B` with a vertex on the defect** as the action of the polynomial
`markedPoly` of `G[B]` on `cutScalar`. -/
theorem oriented_marked (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G d.E B h t r s * (vertexFactor h)⁻¹ *
      cutAction d.D d.G d.E B d.q d.a ν (markedOrbit h t r s hv) volume
        (markedPoly (innerMarks d.D B) (d.G.induced B) (innerSpecies d.G d.E B)
          (d.G.innerWord B d.q) t hg ⟨v,hv⟩ (inner_allowed d.D d.G d.E B d.allowed) hc) := by
  rw [canonical_marked d B hp₀ hc ht hg hv ν hν,cut_action d B ht ν,
    rootH,ite_eq_left (innerMarks_nonempty.mp ⟨v,hv⟩),add_zero]

/-- **The contribution of a set `B` of vertices in the bulk** as the action of the polynomial
`bulkPoly` of `G[B]` on `cutScalar`. Here `A` is the space of all translations of the bulk. -/
theorem oriented_bulk (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G d.E B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      cutAction d.D d.G d.E B d.q d.a ν A volume
        (bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q)) := by
  have hn : ¬(B ∩ d.D).Nonempty :=
    mt innerMarks_nonempty.mpr (Finset.not_nonempty_iff_eq_empty.mpr hd)
  rw [canonical_bulk d B hp₀ hc ht hg hd A ho ν hν,mul_left_comm,cut_action d B ht ν,
    Defect.Diagram.bulk_mass_at,rootH,ite_eq_right hn]
  field_simp [vertexFactor_ne]

end Diagram

end HTProof.Graph.Defect.Intrinsic
end

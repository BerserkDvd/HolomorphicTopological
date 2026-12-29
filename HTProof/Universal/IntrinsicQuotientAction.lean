module

public import HTProof.Universal.IntrinsicQuotient
public import HTProof.Universal.DefectQuotientAction

/-!
# The contribution of a subgraph as an integral over the contracted graph

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `C` be a set of vertices, and fix positive Schwinger times of the edges outside `C`. A
polynomial in the momenta of the vertices in `C` acts on the function `cutScalar`, which is given by
the test form and the propagators of the edges outside `C`. This action is an integral over the
positions of the contracted graph (`quotient_action`). The integrand is `quotientDensity` at the
polynomial after the substitution `Graph.momentumOperator`, and the integral `quotientIntegral`
converges absolutely.

Let the dimension and the codimension of the defect be positive, let `τ(Γ[C]) = 0`, and let the
induced graph be connected. The contribution `Diagram.insertion` of `C` is then such an integral,
times a sign and in the first of the following cases times `π^h`:

* `Diagram.quotient_marked`: if `C` has a vertex on the defect, with the polynomial `markedPoly` of
  the induced graph. The common position of the vertices in `C` is integrated over the defect.
* `Diagram.quotient_bulk`: if `C` lies in the bulk, with the polynomial `Graph.insertionPoly` of the
  induced graph without a defect, or zero if this graph is not Laman. The common position is
  integrated over the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (C : Finset (Fin n))

open MeasureTheory MvPolynomial
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)
  (μ : Measure W) [μ.IsAddHaarMeasure]

/-- The sign `cutSign` is not zero. -/
theorem cutSign_ne : cutSign D G E C h t r s ≠ 0 := by
  rw [cutSign,edgeSign,before_eq,after_eq]
  simp

/-- The integrand of the contracted graph as a linear functional on polynomials, with the powers of
`π` in the volume of the positions. The point `z` consists of the common position of the vertices in
`C` and of the positions of the other vertices. -/
def quotientDensity (z : W × Spectators D C h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r • quotientAt D G E C u a τ (quotientPosition D C O z)

/-- The integral of `quotientDensity` at the polynomial `P` over the positions of the contracted
graph. -/
def quotientIntegral (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  ∫ z, quotientDensity D G E C u a τ O z P ∂(μ.prod volume)

/-- The function `cutScalar` of the test form and the propagators of the edges outside `C` decays
outside `C`, in the sense of `DecaysOutside`. -/
theorem cutScalar_decays (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    DecaysOutside G C (cutScalar D G E C u a τ) := by
  have h := (exteriorScalar_decays D G E C u a
    (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ ha ht).const_smul
      (cutSign D G E C h t r s)⁻¹
  rwa [exterior_cut,smul_smul,inv_mul_cancel₀ (cutSign_ne D G E C),one_smul] at h

/-- **The action of a polynomial in the momenta** of the vertices in `C` on the function `cutScalar`
is an absolutely convergent integral over the positions of the contracted graph, if the polynomial
contains no normal momentum of a vertex on the defect. -/
theorem quotient_action (had : E ⊆ G.edgeSet D) (hg : G.Connected) (ha : IsTestData a)
    (ht : ∀ e, 0 < τ e) {P : Momenta C.card h r} (hP : P ∈ allowedSpan (innerMarks D C) h r) :
    Integrable (fun z => quotientDensity D G E C u a τ O z
      (aeval (G.momentumOperator C) P)) (μ.prod volume) ∧
    cutAction D G E C u a τ O μ P =
      quotientIntegral D G E C u a τ O μ (aeval (G.momentumOperator C) P) := by
  obtain ⟨hi,he⟩ := placed_quotient D O μ (cutScalar_decays D G E C u a τ ha ht) hg
    (fun l z => quotient_jet D G E C u a τ had O z ha ht l) hP
  exact ⟨hi.const_mul _,(congrArg _ he).trans (integral_const_mul _ _).symm⟩

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

/-- **The contribution of a set `B` with a vertex on the defect**, at fixed positive times of the
other edges: the integral over the positions of the contracted graph with the polynomial
`markedPoly` of the induced graph, after the substitution for the momenta. The factor is the sign
`insertionOrientation` times `π^h`. -/
theorem quotient_marked (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G d.E B h t r s * (vertexFactor h)⁻¹ *
      quotientIntegral d.D d.G d.E B d.q d.a ν (markedOrbit h t r s hv) volume
        (aeval (d.G.momentumOperator B)
          (markedPoly (innerMarks d.D B) (d.G.induced B) (innerSpecies d.G d.E B)
            (d.G.innerWord B d.q) t hg ⟨v,hv⟩ (inner_allowed d.D d.G d.E B d.allowed) hc)) := by
  rw [oriented_marked d B hp₀ hc ht hg hv ν hν]
  exact congrArg (_ * ·) (quotient_action d.D d.G d.E B d.q d.a ν _ volume d.allowed d.connected
    d.test hν (marked_allowed _ _ _ _ hg ⟨v,hv⟩ (inner_allowed d.D d.G d.E B d.allowed) hc)).2

/-- **The contribution of a set `B` in the bulk**, at fixed positive times of the other edges: a
sign times the integral over the positions of the contracted graph with the polynomial of the
induced graph without a defect, after the substitution for the momenta. It is zero if the induced
graph is not Laman. -/
theorem quotient_bulk (hp₀ : 0 < h+t) (hc : 0 < r+s) (ht : tau d.D d.G d.E B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G d.E B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      quotientIntegral d.D d.G d.E B d.q d.a ν A volume
        (if (d.G.induced B).Laman (h+r) (t+s) then d.G.insertionPoly B (t+s) d.q else 0) := by
  have ha : bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q) ∈
      allowedSpan (innerMarks d.D B) h r := by rw [hd]; exact allowed_empty _
  rw [oriented_bulk d B hp₀ hc ht hg hd A ho ν hν,
    (quotient_action d.D d.G d.E B d.q d.a ν A volume d.allowed d.connected d.test hν ha).2,
    substitute_bulk]
  rfl

end Diagram

end HTProof.Graph.Defect.Intrinsic
end

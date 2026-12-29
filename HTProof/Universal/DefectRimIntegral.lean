module

public import HTProof.Universal.DefectQuotientAction
public import HTProof.Universal.DefectRimQuotient

/-!
# The action on the contracted graph with a marked edge as an integral

Layer U, for statement U7 of `SPEC.md` with a defect (section 7). Let the differential of the
Schwinger time of an edge `j` outside a set `C` of vertices be inserted into the integrand of a
graph `Γ`. The statements are those of `DefectQuotientAction.lean` for this integrand. A polynomial
in the momenta of the vertices in `C` acts on the contracted test (`cutAction`) by an absolutely
convergent integral over the orbit, the space of the common translations of the vertices in `C`, and
over the positions of the other vertices (`quotient_action`).

Let `Γ[C]` be connected with `τ(Γ[C]) = 0`. Then the contribution `insertion` of `C`, that is, the
limit for small times of the edges in `C`, is an integral over the positions of the contracted
graph: `quotient_marked` if `C` contains a vertex on the defect, and `quotient_bulk` if it does not.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (j : Fin (G.edgeSet C)ᶜ.card)

open MeasureTheory MvPolynomial
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)
  (μ : Measure W) [μ.IsAddHaarMeasure]

/-- The integrand of the contracted graph with the marked edge `j`, as a functional on polynomials,
with the power of `π` in the volume of its positions. The vertices in `C` are at the point `z.1` of
the orbit and the others are at `z.2`. -/
def quotientDensity (z : W × Spectators D C h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r • quotientAt D G C j u a τ (quotientPosition D C O z)

/-- The integral of `quotientDensity` over the orbit and over the positions of the vertices outside
`C`. -/
def quotientIntegral (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  ∫ z, quotientDensity D G C j u a τ O z P ∂(μ.prod volume)

/-- The contracted test `cutScalar` decays outside `C`. -/
theorem cutScalar_decays (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    DecaysOutside G C (cutScalar D G C j u a τ) := by
  have h := (exteriorScalar_decays (G.outerEdge C j).val D G C u a
    (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ ha ht).const_smul
      (cutSign D G C h t r s)⁻¹
  rwa [exterior_cut _ _ _ _ _ _ _ ht,smul_smul,inv_mul_cancel₀ (cutSign_ne D G C),one_smul] at h

/-- **The action on the contracted test** as an integral over the positions of the contracted
graph. -/
theorem quotient_action (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    {P : Momenta C.card h r} (hP : P ∈ allowedSpan (innerMarks D C) h r) :
    Integrable (fun z => quotientDensity D G C j u a τ O z
      (aeval (G.momentumOperator C) P)) (μ.prod volume) ∧
    cutAction D G C j u a τ O μ P =
      quotientIntegral D G C j u a τ O μ (aeval (G.momentumOperator C) P) := by
  obtain ⟨hi,he⟩ := placed_quotient D O μ (cutScalar_decays D G C j u a τ ha ht) hg
    (fun l z => quotient_jet D G C j u a τ O z ha ht l) hP
  exact ⟨hi.const_mul _,(congrArg _ he).trans (integral_const_mul _ _).symm⟩

variable (d : Diagram h t r s) (B : Finset (Fin d.n))
  (j : Fin (d.G.edgeSet B)ᶜ.card)

/-- The contribution of a set `B` which contains a vertex on the defect, with `τ(Γ[B]) = 0` and
connected induced graph, is the integral over the positions of the contracted graph for the
polynomial `mixedPoly` of the induced graph with the substitution `momentumOperator`, up to the sign
`insertionOrientation` and a power of `π`. -/
theorem quotient_marked (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    insertion d (d.G.outerEdge B j).val B ν =
      insertionOrientation d.D d.G B h t r s * (vertexFactor h)⁻¹ *
      quotientIntegral d.D d.G B j d.q d.a ν (markedOrbit h t r s hv) volume
        (aeval (d.G.momentumOperator B)
          (mixedPoly (innerMarks d.D B) (d.G.induced B) (d.G.innerWord B d.q).get
            t hg ⟨v,hv⟩ hc)) := by
  rw [oriented_marked d B j hc ht hg hv ν hν]
  exact congrArg (_ * ·) (quotient_action d.D d.G B j d.q d.a ν _ volume d.connected
    d.test hν (poly_allowed _ _ _ hg ⟨v,hv⟩ hc)).2

/-- The contribution of a set `B` of vertices in the bulk, with `τ(Γ[B]) = 0` and connected induced
graph, is the integral over the positions of the contracted graph for the polynomial `insertionPoly`
of the induced graph, up to a sign. It is zero if the induced graph is not a Laman graph. -/
theorem quotient_bulk (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    insertion d (d.G.outerEdge B j).val B ν = insertionOrientation d.D d.G B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      quotientIntegral d.D d.G B j d.q d.a ν A volume
        (if (d.G.induced B).Laman (h+r) (t+s) then d.G.insertionPoly B (t+s) d.q else 0) := by
  have ha : bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q) ∈
      allowedSpan (innerMarks d.D B) h r := by rw [hd]; exact allowed_empty _
  rw [oriented_bulk d B j hc ht hg hd A ho ν hν,
    (quotient_action d.D d.G B j d.q d.a ν A volume d.connected d.test hν ha).2,substitute_bulk]
  rfl


end HTProof.Graph.Defect.Rim
end

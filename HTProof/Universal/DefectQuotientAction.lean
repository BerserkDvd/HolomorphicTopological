module

public import HTProof.Universal.DefectQuotient

/-!
# The action of a polynomial on the contracted graph as an integral

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `C` be a set of vertices of
a graph `Γ`, and fix positive Schwinger times of the edges outside `C`, that is, of those which do
not have both ends in `C`. The *contracted test* `cutScalar` is the integrand made of the test form
and of the propagators of these edges, with the differentials of the positions of the vertices in
`C` identified. It is a function of the positions of all vertices. A polynomial in the momenta of
the vertices in `C` acts on it (`cutAction`): it is applied as a holomorphic differential operator
in the positions of these vertices, they are put at the same point, and one integrates over this
point and over the positions of the other vertices. The common point runs over the orbit (`Orbit`),
the space of the common translations of the vertices in `C`.

On the contracted graph these derivatives are derivatives of the test form and derivatives in the
shifts of the edges outside `C` (`quotient_jet`). So the action is an absolutely convergent integral
over the positions of the contracted graph (`quotient_action`). Only the decay of the contracted
test outside `C` is used (`placed_quotient`).

Let `Γ[C]` be connected with `τ(Γ[C]) = 0`. With the polynomial of `Γ[C]` this gives the
contribution `insertion C` of the collision of the vertices in `C`: `Diagram.quotient_marked` if `C`
contains a vertex on the defect, and `Diagram.quotient_bulk` if it does not.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory MvPolynomial
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)
  (μ : Measure W) [μ.IsAddHaarMeasure]

/-- The sign `cutSign` of splitting the differentials is not zero. -/
theorem cutSign_ne : cutSign D G C h t r s ≠ 0 := by
  rw [cutSign,edge_sign_eq,before_eq,after_eq]
  simp

/-- The integrand of the contracted graph, as a functional on polynomials, with the power of `π` in
the volume of its positions. The vertices in `C` are at the point `z.1` of the orbit and the others
are at `z.2`. -/
def quotientDensity (z : W × Spectators D C h t r s) :
    Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  normalization (outerMarks D C) h r • quotientAt D G C u a τ (quotientPosition D C O z)

/-- The integral of `quotientDensity` over the orbit and over the positions of the vertices outside
`C`. -/
def quotientIntegral (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :=
  ∫ z, quotientDensity D G C u a τ O z P ∂(μ.prod volume)

/-- The contracted test `cutScalar` decays outside `C`. -/
theorem cutScalar_decays (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    DecaysOutside G C (cutScalar D G C u a τ) := by
  have h := (exteriorScalar_decays D G C u a
    (relativeVolume (innerMarks D C) (G.edgeSet C).card h t r s) τ ha ht).const_smul
      (cutSign D G C h t r s)⁻¹
  rwa [exterior_cut _ _ _ _ _ _ ht,smul_smul,inv_mul_cancel₀ (cutSign_ne D G C),one_smul] at h

variable {G C}

/-- **The action on a function which decays outside `C`**, if its derivatives in the positions of
the vertices in `C` are given by linear functionals `Q z` of the substituted polynomials. The
integral converges absolutely. -/
theorem placed_quotient {F : Positions n (h+r) (t+s) → ℂ} (hF : DecaysOutside G C F)
    (hg : G.Connected)
    {Q : W × Spectators D C h t r s → Module.Dual ℂ (MvPolynomial (G.InsertionVar C (h+r)) ℂ)}
    (hQ : ∀ (l : List (Fin C.card × Fin (h+r))) z,
      placedJet D C F O l z = Q z (aeval (G.momentumOperator C) (variablesOf l)))
    {P : Momenta C.card h r} (hP : P ∈ allowedSpan (innerMarks D C) h r) :
    Integrable (fun z => Q z (aeval (G.momentumOperator C) P)) (μ.prod volume) ∧
    placedAction D C F O μ P = ∫ z, Q z (aeval (G.momentumOperator C) P) ∂(μ.prod volume) := by
  unfold allowedSpan at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l,hl,rfl⟩ := hP
    obtain ⟨d,hd,hperm⟩ := variablesOf_monomial l
    have hw : ∀ i ∈ (Finsupp.toMultiset d).toList, Allowed (innerMarks D C) h r i :=
      fun i hi => hl i (hperm.mem_iff.mp hi)
    have he (z) : Q z (aeval (G.momentumOperator C) (variablesOf l)) =
        placedJet D C F O (Finsupp.toMultiset d).toList z := by
      rw [hQ,hd,variablesOf_list]
    simp_rw [he]
    refine ⟨(placed_jet D μ hF hg O _ hw).1,?_⟩
    rw [hd,placed_monomial]
  | zero => simp
  | add P Q _ _ hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1,by rw [integral_add hp.1 hq.1,hp.2,hq.2]⟩
  | smul c P _ hp =>
    simp only [map_smul,smul_eq_mul]
    exact ⟨hp.1.const_mul _,by rw [integral_const_mul,hp.2]⟩

variable (G C)

/-- **The action on the contracted test** as an integral over the positions of the contracted
graph. -/
theorem quotient_action (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    {P : Momenta C.card h r} (hP : P ∈ allowedSpan (innerMarks D C) h r) :
    Integrable (fun z => quotientDensity D G C u a τ O z
      (aeval (G.momentumOperator C) P)) (μ.prod volume) ∧
    cutAction D G C u a τ O μ P =
      quotientIntegral D G C u a τ O μ (aeval (G.momentumOperator C) P) := by
  obtain ⟨hi,he⟩ := placed_quotient D O μ (cutScalar_decays D G C u a τ ha ht) hg
    (fun l z => quotient_jet D G C u a τ O z ha ht l) hP
  exact ⟨hi.const_mul _,(congrArg _ he).trans (integral_const_mul _ _).symm⟩

/-- The substitution `f` for the momenta in the polynomial `bulkPoly` of a graph. The result is zero
if the graph is not a Laman graph in the bulk. -/
theorem substitute_bulk {ι : Type} (q : List (Fin m × Fin (h+r))) (T : ℕ)
    (f : Fin n × Fin (h+r) → MvPolynomial ι ℂ) :
    aeval f (bulkPoly G T q) = if G.Laman (h+r) T then G.substituteI T q f else 0 := by
  rw [bulkPoly]
  split
  · cases n with
    | zero => exact map_zero (aeval f)
    | succ n =>
      cases m with
      | zero => exact map_zero (aeval f)
      | succ m =>
        have he : (aeval f).comp (aeval (fun i : Fin n × Fin (h+r) =>
              (MvPolynomial.X (i.1.castSucc,i.2) : MvPolynomial (Fin (n+1) × Fin (h+r)) ℂ))) =
            aeval (fun i : Fin n × Fin (h+r) => f (i.1.castSucc,i.2)) := by
          ext
          simp
        exact DFunLike.congr_fun he (G.momentumPoly T q.get)
  · exact map_zero _

namespace Diagram
variable (d : Diagram h t r s) (B : Finset (Fin d.n))

/-- **The contribution of a set `B` which contains a vertex on the defect**, with `τ(Γ[B]) = 0` and
connected induced graph. It is the integral over the positions of the contracted graph, for the
polynomial `mixedPoly` of the induced graph with the substitution `momentumOperator`. The factor is
the sign `insertionOrientation` and a power of `π`. -/
theorem quotient_marked (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) {v : Fin B.card} (hv : v ∈ innerMarks d.D B)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G B h t r s * (vertexFactor h)⁻¹ *
      quotientIntegral d.D d.G B d.q d.a ν (markedOrbit h t r s hv) volume
        (aeval (d.G.momentumOperator B)
          (mixedPoly (innerMarks d.D B) (d.G.induced B) (d.G.innerWord B d.q).get
            t hg ⟨v,hv⟩ hc)) := by
  rw [oriented_marked d B hc ht hg hv ν hν]
  exact congrArg (_ * ·) (quotient_action d.D d.G B d.q d.a ν _ volume d.connected
    d.test hν (poly_allowed _ _ _ hg ⟨v,hv⟩ hc)).2

/-- **The contribution of a set `B` of vertices in the bulk**, with `τ(Γ[B]) = 0` and connected
induced graph. It is the integral over the positions of the contracted graph, for the polynomial
`insertionPoly` of the induced graph, up to a sign. It is zero if the induced graph is not a Laman
graph. -/
theorem quotient_bulk (hc : 0 < r+s) (ht : tau d.D d.G B h t r s = 0)
    (hg : (d.G.induced B).Connected) (hd : innerMarks d.D B = ∅)
    (A : Orbit (innerMarks d.D B) h t r s (Space (h+r) (t+s))) (ho : ∀ z, A.e z = z)
    (ν : ↥(d.G.edgeSet B)ᶜ → ℝ) (hν : ∀ i, 0 < ν i) :
    d.insertion B ν = insertionOrientation d.D d.G B h t r s *
      (-1 : ℂ)^((h+r+(t+s))*(B.card-1)) *
      quotientIntegral d.D d.G B d.q d.a ν A volume
        (if (d.G.induced B).Laman (h+r) (t+s) then d.G.insertionPoly B (t+s) d.q else 0) := by
  have ha : bulkPoly (d.G.induced B) (t+s) (d.G.innerWord B d.q) ∈
      allowedSpan (innerMarks d.D B) h r := by rw [hd]; exact allowed_empty _
  rw [oriented_bulk d B hc ht hg hd A ho ν hν,
    (quotient_action d.D d.G B d.q d.a ν A volume d.connected d.test hν ha).2,substitute_bulk]
  rfl

end Diagram

end HTProof.Graph.Defect
end

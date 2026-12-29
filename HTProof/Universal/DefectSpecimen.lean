module

public import HTProof.Universal.DefectPlaced

/-!
# Holomorphic insertion into the exterior integrand

Layer U, for section 7 of `SPEC.md`, U8(d). Let `F` be a function of the positions of all vertices
of a connected graph which decays outside the set `C` of vertices (`DecaysOutside`), and let the
vertices in `C` move together along an orbit `O`. A holomorphic derivative of the integral of `F`
over the orbit and over the positions of the other vertices is the absolutely convergent integral of
the corresponding derivative of `F` (`placed_jet`). Here the vertices on the defect are
differentiated only along the defect.

In this way the polynomials in the momenta of the vertices in `C` act on `F` (`placedAction`). The
integral of `F` over the positions of the other vertices is represented by a test form with compact
support in one position, and the polynomials act on this test form (`orbitAction`) as they do on `F`
(`placed_probe`). So the cutoff in the choice of the test form is absent from the result.

For the exterior test of a graph (`exteriorScalar`) the derivatives act on the propagators of the
edges outside `C` and on the test form.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory FibreEnvelope
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (F : Positions n (h+r) (t+s) → ℂ) (O : Orbit (innerMarks D C) h t r s W)

/-- The derivative of `F` along a word of holomorphic directions of the vertices in `C`, with these
vertices at the point `z.1` of the orbit and the others at `z.2`. -/
def placedJet (l : List (Fin C.card × Fin (h+r))) (z : W × Spectators D C h t r s) : ℂ :=
  positionWord (l.map (placed C)) F (place D C h t r s (O.ρ z.1,z.2))

/-- The derivatives commute with a constant factor. -/
theorem placedJet_smul (c : ℂ) (l : List (Fin C.card × Fin (h+r))) :
    placedJet D C (c • F) O l = c • placedJet D C F O l := by
  funext z
  rw [placedJet,positionWord_smul]
  rfl

section Actions

variable [MeasurableSpace W] (μ : Measure W)

/-- The action of a polynomial in the momenta of the vertices in `C` on `F`: a monomial gives the
integral of the corresponding derivative over the orbit and the positions of the other vertices. -/
def placedAction : Module.Dual ℂ (Momenta C.card h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, placedJet D C F O (Finsupp.toMultiset d).toList z ∂(μ.prod volume)

/-- The action of a monomial. -/
theorem placed_monomial (d : Fin C.card × Fin (h+r) →₀ ℕ) :
    placedAction D C F O μ (MvPolynomial.monomial d 1) =
      ∫ z, placedJet D C F O (Finsupp.toMultiset d).toList z ∂(μ.prod volume) :=
  Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d

/-- The action is linear in `F` for constant factors. -/
theorem placedAction_smul (c : ℂ) :
    placedAction D C (c • F) O μ = c • placedAction D C F O μ := by
  refine (MvPolynomial.basisMonomials _ ℂ).ext fun d => ?_
  rw [LinearMap.smul_apply,MvPolynomial.coe_basisMonomials,placed_monomial,placed_monomial,
    placedJet_smul]
  exact integral_smul c _

/-- The action of a polynomial in the momenta on a function `g` of the positions of the vertices in
`C`: a monomial gives the integral of the corresponding derivative over the orbit. -/
def orbitAction (g : Positions C.card (h+r) (t+s) → ℂ) :
    Module.Dual ℂ (Momenta C.card h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, positionWord (Finsupp.toMultiset d).toList g (fun _ => O.e z) ∂μ

/-- The action of a monomial. -/
theorem orbit_monomial (g : Positions C.card (h+r) (t+s) → ℂ)
    (d : Fin C.card × Fin (h+r) →₀ ℕ) :
    orbitAction D C O μ g (MvPolynomial.monomial d 1) =
      ∫ z, positionWord (Finsupp.toMultiset d).toList g (fun _ => O.e z) ∂μ :=
  Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d

end Actions

/-- Along an orbit the vertices in `C` have the same position. -/
theorem Orbit.parallel_shift {C : Finset (Fin n)} (O : Orbit (innerMarks D C) h t r s W) (w : W) :
    parallel D C (O.ρ w) := fun i j => (O.shift _ i).trans (O.shift _ j).symm

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (μ : Measure W)
  [μ.IsAddHaarMeasure] {G : Graph n m} {C F} (hF : DecaysOutside G C F) (hg : G.Connected)

include hF hg

/-- **The derivatives pass under the integral** over the orbit and the positions of the
spectators. -/
theorem placed_jet (O : Orbit (innerMarks D C) h t r s W) (l : List (Fin C.card × Fin (h+r)))
    (hl : ∀ i ∈ l, Allowed (innerMarks D C) h r i) :
    Integrable (placedJet D C F O l) (μ.prod volume) ∧
      differentiate (velocity (innerMarks D C) h t r s) l
        (O.average μ (overSpectators D C F)) 0 =
      ∫ z, placedJet D C F O l z ∂(μ.prod volume) := by
  obtain ⟨g,hg',hf,he⟩ := hF.marginal D hg μ O.injective O.parallel_shift
  obtain ⟨v,c,_,hb⟩ := hF
  let L := evaluateAt D C O
  change Enveloped g (F ∘ L) at hf
  change O.average μ (overSpectators D C F) = FibreEnvelope.marginal _ (F ∘ L) at he
  let U := horizontal (W × Spectators D C h t r s) (velocity (innerMarks D C) h t r s)
  have hx : differentiate U l (F ∘ L) = positionWord (l.map (placed C)) F ∘ L :=
    evaluate_word D C O hb l hl
  have hz : (fun z => differentiate U l (F ∘ L) (0,z)) = placedJet D C F O l := by
    funext z
    rw [hx,Function.comp_apply]
    exact congrArg (positionWord (l.map (placed C)) F) (evaluate_origin D C O _ _)
  rw [← hz,he,word_marginal hg' hf]
  exact ⟨hg'.integrable (differentiate_test hf U l) 0,rfl⟩

/-- **A test form in place of the spectators.** The integral of `F` over the positions of the
spectators has a representative with compact support in one position. The polynomials in the momenta
act on it as on `F`. -/
theorem placed_probe (O : Orbit (innerMarks D C) h t r s W)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ (B : Probe C.card h t r s) (g : Positions C.card (h+r) (t+s) → ℂ),
      Representative (innerMarks D C) (overSpectators D C F) b B ∧
      (∀ x, B.a x = g x • b) ∧ BoundedDerivs g ∧
      ∀ P ∈ allowedSpan (innerMarks D C) h r,
        orbitAction D C O μ g P = placedAction D C F O μ P := by
  obtain ⟨B,g,hr,hB,hg',⟨K,hK,hz⟩,he⟩ :=
    O.compact μ _ (hF.average D hg μ O.injective O.parallel_shift) b
  refine ⟨B,g,hr,hB,Enveloped.boundedDerivs hg',fun P hP => ?_⟩
  unfold allowedSpan at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l,hl,rfl⟩ := hP
    obtain ⟨d,hd,hperm⟩ := variablesOf_monomial l
    have hw : ∀ i ∈ (Finsupp.toMultiset d).toList, Allowed (innerMarks D C) h r i :=
      fun i hi => hl i (hperm.mem_iff.mp hi)
    rw [hd,orbit_monomial,placed_monomial,O.average_jet μ hg' hK hz _ hw,he]
    exact (placed_jet D μ hF hg O _ hw).2
  | zero => rw [map_zero,map_zero]
  | add x z _ _ hx hz => rw [map_add,map_add,hx,hz]
  | smul c x _ hx => rw [map_smul,map_smul,hx]

end HTProof.Graph.Defect
end

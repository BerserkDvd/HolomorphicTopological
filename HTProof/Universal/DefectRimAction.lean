module

public import HTProof.Universal.DefectRimJet
public import HTProof.Universal.DefectRimProbe

/-!
# Two-mark insertion on orbit representatives

Section 7, U7. Compute the local differential operator on a
representative and move its jets under the exterior integral.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s k : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ) (O : Orbit (innerMarks D C) h t r s W)
  (μ : Measure W) [μ.IsAddHaarMeasure]

def exteriorAction : Module.Dual ℂ (Momenta C.card h r) :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ fun d =>
    ∫ z, exteriorJet ω D G C u a y τ O (Finsupp.toMultiset d).toList z ∂(μ.prod volume)

omit [BorelSpace W] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ W] in
theorem exterior_monomial (d : Fin C.card × Fin (h+r) →₀ ℕ) :
    exteriorAction ω D G C u a y τ O μ (MvPolynomial.monomial d 1) =
      ∫ z, exteriorJet ω D G C u a y τ O (Finsupp.toMultiset d).toList z ∂(μ.prod volume) :=
  Module.Basis.constr_basis (MvPolynomial.basisMonomials _ ℂ) ℂ _ d

theorem exterior_probe (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ (B : Probe C.card h t r s) (g : Positions C.card (h+r) (t+s) → ℂ),
      Representative (innerMarks D C) (smear ω D G C u a y τ) b B ∧
      (∀ x, B.a x = g x • b) ∧ BoundedDerivs g ∧
      ∀ P ∈ allowedSpan (innerMarks D C) h r,
        orbitAction D C O μ g P = exteriorAction ω D G C u a y τ O μ P := by
  have hp (w) : parallel D C (O.ρ w) := fun i j => (O.shift _ i).trans (O.shift _ j).symm
  have hf := average_test ω D G C u a y τ μ O.ρ hg ha ht O.injective hp
  obtain ⟨B,g,hr,hB,hg',⟨K,hK,hz⟩,he⟩ := O.compact μ _ hf b
  refine ⟨B,g,hr,hB,⟨hg'.1,by simpa using hg'.2⟩,?_⟩
  intro P hP
  unfold allowedSpan at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l,hl,rfl⟩ := hP
    obtain ⟨d,hd,hperm⟩ := variablesOf_monomial l
    have hw : ∀ i ∈ (Finsupp.toMultiset d).toList, Allowed (innerMarks D C) h r i :=
      fun i hi => hl i (hperm.mem_iff.mp hi)
    rw [hd,orbit_monomial,exterior_monomial,O.average_jet μ hg' hK hz _ hw,he]
    exact (exterior_jet ω D G C u a y τ O μ hg ha ht _ hw).2
  | zero => rw [map_zero,map_zero]
  | add x z _ _ hx hz => rw [map_add,map_add,hx,hz]
  | smul c x _ hx => rw [map_smul,map_smul,hx]

variable (d : Diagram h t r s) (ω : Fin (d.m+1)) (S : Finset (Fin d.n))

theorem insertion_of_probe (hc : 0 < r+s) (ht : tau d.D d.G S h t r s = 0)
    (hn : S.Nonempty) (hg : (d.G.induced S).Connected)
    (τ : ↥(d.G.edgeSet S)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i)
    {b : Grassmann (PosDir S.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks d.D S) (d.G.edgeSet S).card h t r s)}
    (hy : Normalized (innerMarks d.D S) (d.G.induced S) b y)
    {B : Probe S.card h t r s}
    (hB : Representative (innerMarks d.D S) (smear ω d.D d.G S d.q d.a y τ) b B) :
    insertion d ω S τ = d.relativeFactor S *
      localValue (innerMarks d.D S) (d.G.induced S) (d.G.innerWord S d.q).get B := by
  have hh := fixed_of_flow d ω S τ hτ B
    (flow_representative ω d.D d.G d.q S d.a d.connected d.test hy hB)
  apply tendsto_nhds_unique (insertion_limit d ω S hc ht hn hg τ hτ)
  exact ((probe_limit _ _ _ B hg hc).const_mul _).congr'
    (eventually_nhdsWithin_of_forall fun a ha => (hh a ha).symm)


end HTProof.Graph.Defect.Rim
end

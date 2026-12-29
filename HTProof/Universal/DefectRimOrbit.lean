module

public import HTProof.Universal.DefectOrbitFlow
public import HTProof.Universal.DefectRimObserved

/-!
# Compact inner tests with an exterior mark

Layer U, for section 7 of `SPEC.md`, U7. The statements of `DefectSmear.lean` and
`DefectOrbitFlow.lean` for the flux with an additional marked edge `ω` outside the tight set `C`. At
fixed times of the edges outside `C` it is the flux of the graph induced on `C`, for a test form
which represents the integral over the positions of the spectators.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open Grassmann GraphDir MeasureTheory
open scoped Classical
variable {n m k h t r s : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (C : Finset (Fin n)) (a : TestForm n (h+r) (t+s))

/-- **The marked flux of a graph through an upper face of an edge in `C`** is the integral of the
kernel of the graph induced on `C` times the integral over the positions of the spectators. -/
theorem flow_smear (hg : G.Connected) (ha : IsTestData a) {τ : ↥(G.edgeSet C)ᶜ → ℝ}
    {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) b y) {ν : Times m} (hp : ∀ e, 0 < ν e)
    (he : ∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) (i : Fin (G.edgeSet C).card) :
    let K := fun x => normalization D h r * pointPair (innerMarks D C) (G.induced C)
      (G.innerWord C u).get b i (fun l => ν (G.innerEdge C l)) x
    Integrable (fun x => K x * smear ω D G C u a y τ x) ∧
      Second.flow ω D G u a (G.innerEdge C i) ν = ∫ x, K x * smear ω D G C u a y τ x := by
  refine integral_overSpectators D C
    (Second.dominated ω D u hg ha hp (time (G.innerEdge C i))).integrable fun x w => ?_
  have H := externalTest_eq ω D G C u (p := ambient D (combine D C h t r s (x,w),ν))
    (q := ambient D (combine D C h t r s (x,w),frozen (G.edgeSet C) τ)) rfl
    (fun j hj => frozen_eq he hj) (fun j _ => hp j) (a (place D C h t r s (x,w)))
  rw [field_inside ω D G C u a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),map_smul,
    smul_eq_mul]
  exact (congrArg (fun F : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
    normalization D h r * (_ * F y)) H).trans (mul_assoc _ _ _).symm

/-- **The marked flux of the graph as a flux of the graph induced on `C`**, for a representative `B`
of the integral over the positions of the spectators. -/
theorem flow_representative (hg : G.Connected) (ha : IsTestData a)
    {τ : ↥(G.edgeSet C)ᶜ → ℝ} {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) b y)
    {B : Probe C.card h t r s}
    (hB : Representative (innerMarks D C) (smear ω D G C u a y τ) b B) :
    ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      Second.flow ω D G u a (G.innerEdge C i) ν =
        normalization D h r / normalization (innerMarks D C) h r *
          flow (innerMarks D C) (G.induced C) (G.innerWord C u).get B.a i
            (fun l => ν (G.innerEdge C l)) := by
  intro ν hp he i
  obtain ⟨hi,hf⟩ := flow_smear ω D G u C a hg ha hy hp he i
  exact hf.trans (represent_flow _ _ _ b i _ (fun _ => hp _) hB _ hi)

/-- There is a test form `B` which represents the spectators for all edges in `C` and all times of
the edges in `C`. -/
theorem compact_flow (hg : G.Connected) (ha : IsTestData a) (ht : tau D G C h t r s = 0)
    (hn : C.Nonempty) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ B : Probe C.card h t r s, ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      Second.flow ω D G u a (G.innerEdge C i) ν =
        normalization D h r / normalization (innerMarks D C) h r *
          flow (innerMarks D C) (G.induced C) (G.innerWord C u).get B.a i
            (fun l => ν (G.innerEdge C l)) := by
  have ht' : tau (innerMarks D C) (G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ ht'
  obtain ⟨B,hB⟩ := (exteriorScalar_decays ω D G C u a y τ ha hτ).representative D hg hn b
  exact ⟨B,flow_representative ω D G u C a hg ha hy hB⟩

end HTProof.Graph.Defect.Rim
end

module

public import HTProof.Universal.DefectRimObserved

/-!
# Compact inner tests with an exterior mark

Section 7, U7. At fixed exterior times the inner test may be replaced by
a compact representative on its translation orbit.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open SplitPositions Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m k h t r s : ℕ} (ω : Fin m) (D : Finset (Fin n))

local instance configBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

local instance configHaar {p : ℕ} : (volume : Measure (JointSpace n p h t r s)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Positions n h t))
    (volume : Measure (Positions p r s))

theorem smear_compact (G : Graph n m) (C : Finset (Fin n))
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ)
    (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e) (hn : C.Nonempty)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ a', Representative (innerMarks D C) (smear ω D G C u a y τ) b a' := by
  let M := innerMarks D C
  let W := translations M h t r s
  obtain ⟨v,hv⟩ : ∃ v : Fin C.card, M.Nonempty → v ∈ M := by
    by_cases h : M.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨⟨0,Finset.card_pos.mpr hn⟩,fun h' => (h h').elim⟩
  let μ : Measure W := Measure.addHaar
  apply compactify M v hv μ
  exact average_test ω D G C u a y τ μ W.subtypeL hg ha ht W.subtype_injective (fun w => w.prop)

variable (G : Graph n m)
  (u : Fin k → Fin m × Fin (h+r)) (b : Grassmann (PosDir n (h+r) (t+s)))
  (i : Fin m) (τ : Times m)

variable (C : Finset (Fin n)) (a : TestForm n (h+r) (t+s))

theorem flow_representative (hg : G.Connected) (ha : IsTestData a)
    {τ : ↥(G.edgeSet C)ᶜ → ℝ} {b : Grassmann (PosDir C.card (h+r) (t+s))}
    {y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s)}
    (hy : Normalized (innerMarks D C) (G.induced C) b y)
    {B : Probe C.card h t r s}
    (hB : Representative (innerMarks D C) (smear ω D G C u a y τ) b B) :
    ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      Second.flow ω D G u a (G.innerEdge C i) ν = normalization D h r / normalization (innerMarks D C) h r *
        flow (innerMarks D C) (G.induced C) (G.innerWord C u).get B.a i
          (fun l => ν (G.innerEdge C l)) := by
  intro ν hp he i
  let M := innerMarks D C
  let K := pointPair M (G.induced C) (G.innerWord C u).get b i (fun j => ν (G.innerEdge C j))
  let F := fun z => Second.field ω D G u a (time (G.innerEdge C i)) (z,ν)
  have hi : Integrable F := (Second.dominated ω D u hg ha hp (time (G.innerEdge C i))).integrable
  have hh : (fun x => ∫ w, F (combine D C h t r s (x,w))) =
      fun x => normalization D h r * K x * smear ω D G C u a y τ x := by
    funext x
    rw [smear,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    let z := combine D C h t r s (x,w)
    have H : externalTest ω D G C u (a (merge D h t r s z)) (ambient D (z,ν)) =
        externalTest ω D G C u (a (merge D h t r s z)) (ambient D (z,frozen (G.edgeSet C) τ)) := by
      refine externalTest_eq ω D G C u (p := ambient D (z,ν))
        (q := ambient D (z,frozen (G.edgeSet C) τ)) rfl (fun j hj => ?_) (fun j _ => hp j) _
      change ν j = frozen (G.edgeSet C) τ j
      rw [frozen,dite_eq_left (Finset.mem_compl.mpr hj)]
      exact he ⟨j,Finset.mem_compl.mpr hj⟩
    dsimp only [F]
    rw [field_inside ω D G C u a _ hp i,combine_subpoint,hy _ _ _ (fun j => hp _),
      map_smul,smul_eq_mul,mul_assoc (normalization D h r) (K x)]
    exact congrArg (fun L : Grassmann (Dir M (G.edgeSet C).card h t r s) →ₗ[ℂ] ℂ =>
      normalization D h r * (K x * L y)) H
  have hi' := spectator_integrable D C hi
  rw [hh] at hi'
  change (∫ z, F z) = _
  rw [position_fubini D C hi]
  exact (congrArg (fun U : Inside D C h t r s → ℂ => ∫ x, U x) hh).trans
    (represent_flow M (G.induced C) _ b i _ (fun j => hp _) hB _ hi')

theorem compact_flow (hg : G.Connected) (ha : IsTestData a) (ht : tau D G C h t r s = 0)
    (hn : C.Nonempty) (τ : ↥(G.edgeSet C)ᶜ → ℝ) (hτ : ∀ i, 0 < τ i) :
    ∃ B : Probe C.card h t r s, ∀ ν : Times m, (∀ e, 0 < ν e) →
      (∀ j : ↥(G.edgeSet C)ᶜ, ν j = τ j) → ∀ i : Fin (G.edgeSet C).card,
      Second.flow ω D G u a (G.innerEdge C i) ν = normalization D h r / normalization (innerMarks D C) h r *
        flow (innerMarks D C) (G.induced C) (G.innerWord C u).get B.a i
          (fun l => ν (G.innerEdge C l)) := by
  have ht' : tau (innerMarks D C) (G.induced C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,liftSet_top]
  obtain ⟨b,y,hy⟩ := normalize_pulse _ _ ht'
  obtain ⟨B,hB⟩ := smear_compact ω D G C u a y τ hg ha hτ hn b
  exact ⟨B,flow_representative ω D G u C a hg ha hy hB⟩


end HTProof.Graph.Defect.Rim
end

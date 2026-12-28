module

public import HTProof.Universal.IntrinsicSmear
public import HTProof.Universal.IntrinsicExteriorTest
public import HTProof.Universal.DefectCompact

/-!
# A compact probe for each mixed cluster

Section 7, U8(d). Integrate out spectator positions, then choose a
compact representative along the orbit of common translations. The
exterior clocks remain fixed throughout.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory SplitPositions
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (F : Finset (Fin m)) (C : Finset (Fin n))

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

def specimen (z : Inside D C h t r s × Spectators D C h t r s) :=
  externalTest D G F C u (a (place D C h t r s z))
    (place D C h t r s z,frozen (G.edgeSet C) τ) y

theorem observed (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (μ : Measure W) [μ.IsAddHaarMeasure]
    (A : E × W →L[ℝ] (Inside D C h t r s × Spectators D C h t r s))
    (hi : Function.Injective (fun w => A (0,w))) (hp : ∀ w, parallel D C (A (0,w)).1) :
    ∃ g, FibreEnvelope μ g ∧ Enveloped g (specimen D G F C u a y τ ∘ A) := by
  have hf : ∀ e, 0 < frozen (G.edgeSet C) τ e := by
    intro e
    unfold frozen
    split
    · exact ht _
    · exact one_pos
  obtain ⟨v,c,hc,hb⟩ := external_bound D G F C u a ha hf
  let L := (place D C h t r s).comp A
  let U := (view G C v (h+r) (t+s)).comp L
  have hu : Function.Injective (fun w => U (0,w)) := by
    intro w w' he
    have hz : U (0,w-w') = 0 := by
      rw [show ((0,w-w') : E × W) = (0,w) - (0,w') by simp, map_sub, sub_eq_zero]
      exact he
    have hh := observed_zero D G C hg v _ (hp (w-w')) hz
    apply sub_eq_zero.mp
    apply hi
    exact hh.trans (map_zero A).symm
  exact ⟨_,FibreEnvelope.linear μ U hc hu,(hb y).comp_linear L⟩

local instance spectatorsBorel : @BorelSpace (Spectators D C h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

private theorem rest_haar {k : ℕ} (i : Fin k → Fin n) :
    (volume : Measure (Rest i → Space h t)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (fun _ : Rest i => (volume : Measure (Space h t)))

private theorem prod_haar {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [SigmaCompactSpace A] [SigmaCompactSpace B]
    (ma : Measure A) (mb : Measure B)
    (_ha : ma.IsAddHaarMeasure) (_hb : mb.IsAddHaarMeasure) :
    (ma.prod mb).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ma mb

local instance spectatorsHaar :
    (volume : Measure (Spectators D C h t r s)).IsAddHaarMeasure :=
  prod_haar _ _ (rest_haar (takeVertex C)) (rest_haar (takeFree D C))

theorem smear_test (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    Enveloped 1 (smear D G F C u a y τ) := by
  obtain ⟨g,hg',hf⟩ := observed D G F C u a y τ hg ha ht
    (volume : Measure (Spectators D C h t r s))
    (ContinuousLinearMap.id ℝ _) (fun _ _ he => congrArg Prod.snd he)
    (fun _ i j => by change merge _ _ _ _ _ 0 i = merge _ _ _ _ _ 0 j; rw [map_zero]; rfl)
  exact hg'.enveloped hf

variable (μ : Measure W) [μ.IsAddHaarMeasure] (ρ : W →L[ℝ] Inside D C h t r s)

private theorem finite_prod {A B : Type} [MeasureSpace A] [MeasureSpace B]
    (_ha : SigmaFinite (volume : Measure A)) (_hb : SigmaFinite (volume : Measure B)) :
    SFinite (volume : Measure (A × B)) := inferInstance

private theorem finite_rest {k : ℕ} (i : Fin k → Fin n) :
    SigmaFinite (volume : Measure (Rest i → Space h t)) :=
  Measure.pi.sigmaFinite (fun _ : Rest i => (volume : Measure (Space h t)))

theorem average_test (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (hr : Function.Injective ρ) (hp : ∀ w, parallel D C (ρ w)) :
    Enveloped 1 (fun x => ∫ w, smear D G F C u a y τ (x + ρ w) ∂μ) := by
  let ν := (volume : Measure (Spectators D C h t r s))
  have hh : ν.IsAddHaarMeasure := spectatorsHaar D C
  have hs : SFinite ν := finite_prod (finite_rest (takeVertex C)) (finite_rest (takeFree D C))
  have hij : (μ.prod ν).IsAddHaarMeasure := prod_haar μ ν inferInstance hh
  obtain ⟨g,hg',hf⟩ := observed D G F C u a y τ hg ha ht (μ.prod ν) (shifted D C ρ)
    (shifted_inj D C ρ hr) (fun w => by
      change parallel D C (0 + ρ w.1)
      rw [zero_add]
      exact hp _)
  have he : (fun x => ∫ w, smear D G F C u a y τ (x + ρ w) ∂μ) =
      FibreEnvelope.marginal (μ.prod ν) (specimen D G F C u a y τ ∘ shifted D C ρ) := by
    funext x
    exact (integral_prod _ (hg'.integrable hf x)).symm
  rw [he]
  exact hg'.enveloped hf

local instance configBorel {p : ℕ} : @BorelSpace (JointSpace n p h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

variable {G C}

theorem smear_compact (G : Graph n m) (C : Finset (Fin n))
    (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ)
    (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e) (hn : C.Nonempty)
    (b : Grassmann (PosDir C.card (h+r) (t+s))) :
    ∃ a', Representative (innerMarks D C) (smear D G F C u a y τ) b a' := by
  let M := innerMarks D C
  let W := translations M h t r s
  obtain ⟨v,hv⟩ : ∃ v : Fin C.card, M.Nonempty → v ∈ M := by
    by_cases h : M.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨⟨0,Finset.card_pos.mpr hn⟩,fun h' => (h h').elim⟩
  let μ : Measure W := Measure.addHaar
  apply compactify M v hv μ
  exact average_test D G F C u a y τ μ W.subtypeL hg ha ht W.subtype_injective (fun w => w.prop)

end HTProof.Graph.Defect.Intrinsic
end

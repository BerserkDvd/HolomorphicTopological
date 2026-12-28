module

public import HTProof.Universal.DefectRimSeparate

/-!
# Spectator integrals with two marked times

Section 7, U7. Smooth envelope estimates pass through the spectator
integrals and through simultaneous translations.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open SplitPositions Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m k h t r s : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

def smear (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
    (τ : ↥(G.edgeSet C)ᶜ → ℝ) (x : Inside D C h t r s) : ℂ :=
  ∫ w : Spectators D C h t r s,
    let z := ambient D (combine D C h t r s (x,w),frozen (G.edgeSet C) τ)
    externalTest ω D G C u (a z.1) z y

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

def specimen (z : Inside D C h t r s × Spectators D C h t r s) :=
  externalTest ω D G C u (a (place D C h t r s z))
    (place D C h t r s z,frozen (G.edgeSet C) τ) y

theorem observed (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (μ : Measure W) [μ.IsAddHaarMeasure]
    (A : E × W →L[ℝ] (Inside D C h t r s × Spectators D C h t r s))
    (hi : Function.Injective (fun w => A (0,w))) (hp : ∀ w, parallel D C (A (0,w)).1) :
    ∃ g, FibreEnvelope μ g ∧ Enveloped g (specimen ω D G C u a y τ ∘ A) := by
  have hf : ∀ e, 0 < frozen (G.edgeSet C) τ e := by
    intro e
    unfold frozen
    split
    · exact ht _
    · exact one_pos
  obtain ⟨v,c,hc,hb⟩ := external_bound ω D G C u a ha hf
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
    Enveloped 1 (smear ω D G C u a y τ) := by
  obtain ⟨g,hg',hf⟩ := observed ω D G C u a y τ hg ha ht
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
    Enveloped 1 (fun x => ∫ w, smear ω D G C u a y τ (x + ρ w) ∂μ) := by
  let ν := (volume : Measure (Spectators D C h t r s))
  have hh : ν.IsAddHaarMeasure := spectatorsHaar D C
  have hs : SFinite ν := finite_prod (finite_rest (takeVertex C)) (finite_rest (takeFree D C))
  have hij : (μ.prod ν).IsAddHaarMeasure := prod_haar μ ν inferInstance hh
  obtain ⟨g,hg',hf⟩ := observed ω D G C u a y τ hg ha ht (μ.prod ν) (shifted D C ρ)
    (shifted_inj D C ρ hr) (fun w => by
      change parallel D C (0 + ρ w.1)
      rw [zero_add]
      exact hp _)
  have he : (fun x => ∫ w, smear ω D G C u a y τ (x + ρ w) ∂μ) =
      FibreEnvelope.marginal (μ.prod ν) (specimen ω D G C u a y τ ∘ shifted D C ρ) := by
    funext x
    exact (integral_prod _ (hg'.integrable hf x)).symm
  rw [he]
  exact hg'.enveloped hf


end HTProof.Graph.Defect.Rim
end

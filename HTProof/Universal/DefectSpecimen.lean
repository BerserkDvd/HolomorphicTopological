module

public import HTProof.Universal.DefectPlaced

/-!
# Holomorphic insertion into the exterior integrand

Section 7, U8(d). Every allowed jet of the integrated exterior test
is the absolutely convergent integral of the corresponding ambient
jet. The differentiations act on the exterior propagators as well
as on the uncontracted test fields.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory SplitPositions FibreEnvelope
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

def exteriorScalar (x : Positions n (h+r) (t+s)) :=
  externalTest D G C u (a x) (x,frozen (G.edgeSet C) τ) y

variable (O : Orbit (innerMarks D C) h t r s W) (μ : Measure W) [μ.IsAddHaarMeasure]

def exteriorJet (l : List (Fin C.card × Fin (h+r))) (z : W × Spectators D C h t r s) :=
  positionWord (l.map (placed C)) (exteriorScalar D G C u a y τ)
    (place D C h t r s (O.ρ z.1,z.2))

local instance : @BorelSpace (Spectators D C h t r s) _
    (MeasureSpace.toMeasurableSpace) := Prod.borelSpace

private theorem restMeasure {p : ℕ} (i : Fin p → Fin n) :
    (volume : Measure (Rest i → Space h t)).IsAddHaarMeasure ∧
      SigmaFinite (volume : Measure (Rest i → Space h t)) :=
  ⟨Measure.pi.isAddHaarMeasure (fun _ : Rest i => (volume : Measure (Space h t))),
    Measure.pi.sigmaFinite (fun _ : Rest i => (volume : Measure (Space h t)))⟩

private theorem prod_haar {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [SigmaCompactSpace A] [SigmaCompactSpace B]
    (ma : Measure A) (mb : Measure B)
    (_ha : ma.IsAddHaarMeasure) (_hb : mb.IsAddHaarMeasure) :
    (ma.prod mb).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ma mb

theorem spectatorsMeasure :
    (volume : Measure (Spectators D C h t r s)).IsAddHaarMeasure ∧
      SFinite (volume : Measure (Spectators D C h t r s)) := by
  obtain ⟨ha,ha'⟩ := restMeasure (h := h) (t := t) (takeVertex C)
  obtain ⟨hb,hb'⟩ := restMeasure (h := r) (t := s) (takeFree D C)
  exact ⟨Measure.prod.instIsAddHaarMeasure
    (volume : Measure (Rest (takeVertex C) → Space h t))
    (volume : Measure (Rest (takeFree D C) → Space r s)),inferInstanceAs
    (SFinite ((volume : Measure (Rest (takeVertex C) → Space h t)).prod
      (volume : Measure (Rest (takeFree D C) → Space r s))))⟩

theorem exterior_jet (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (l : List (Fin C.card × Fin (h+r))) (hl : ∀ i ∈ l, Allowed (innerMarks D C) h r i) :
    Integrable (exteriorJet D G C u a y τ O l) (μ.prod volume) ∧
      differentiate (velocity (innerMarks D C) h t r s) l
        (O.average μ (smear D G C u a y τ)) 0 =
      ∫ z, exteriorJet D G C u a y τ O l z ∂(μ.prod volume) := by
  let ν := (volume : Measure (Spectators D C h t r s))
  have hh : ν.IsAddHaarMeasure := (spectatorsMeasure D C).1
  have hs : SFinite ν := (spectatorsMeasure D C).2
  have hij : (μ.prod ν).IsAddHaarMeasure := prod_haar μ ν inferInstance hh
  obtain ⟨g,hg',hf⟩ := observed D G C u a y τ hg ha ht (μ.prod ν) (shifted D C O.ρ)
    (shifted_inj D C O.ρ O.injective) (fun w => by
      change parallel D C (0 + O.ρ w.1)
      rw [zero_add]
      exact fun i j => (O.shift _ i).trans (O.shift _ j).symm)
  let F := exteriorScalar D G C u a y τ
  let L := evaluateAt D C O
  change Enveloped g (F ∘ L) at hf
  have he : O.average μ (smear D G C u a y τ) = marginal (μ.prod ν) (F ∘ L) := by
    funext x
    exact (integral_prod _ (hg'.integrable hf x)).symm
  have hp : ∀ i, 0 < frozen (G.edgeSet C) τ i := by
    intro i
    unfold frozen
    split
    · exact ht _
    · exact one_pos
  obtain ⟨v,c,_,hb⟩ := external_bound D G C u a ha hp
  let V := velocity (innerMarks D C) h t r s
  let U := horizontal (W × Spectators D C h t r s) V
  have hx : differentiate U l (F ∘ L) = positionWord (l.map (placed C)) F ∘ L :=
    evaluate_word D C O (hb y) l hl
  have hz : (fun z => differentiate U l (F ∘ L) (0,z)) = exteriorJet D G C u a y τ O l := by
    funext z
    rw [hx,Function.comp_apply]
    exact congrArg (positionWord (l.map (placed C)) F) (evaluate_origin D C O _ _)
  rw [← hz,he,word_marginal hg' hf]
  exact ⟨hg'.integrable (differentiate_test hf U l) 0,rfl⟩

end HTProof.Graph.Defect
end

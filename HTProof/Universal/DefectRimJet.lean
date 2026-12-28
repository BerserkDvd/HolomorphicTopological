module

public import HTProof.Universal.DefectRimObserved

/-!
# Jets of the two-mark exterior test

Section 7, U7. Differentiate through the spectator integral in each
allowed tangential or holomorphic normal direction.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Rim
open SplitPositions FibreEnvelope Grassmann GraphDir MeasureTheory Filter Topology BoxTrace
open scoped Classical
variable {n m h t r s k : ℕ} (ω : Fin m) (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

def exteriorScalar (x : Positions n (h+r) (t+s)) :=
  externalTest ω D G C u (a x) (x,frozen (G.edgeSet C) τ) y

variable (O : Orbit (innerMarks D C) h t r s W) (μ : Measure W) [μ.IsAddHaarMeasure]

def exteriorJet (l : List (Fin C.card × Fin (h+r))) (z : W × Spectators D C h t r s) :=
  positionWord (l.map (placed C)) (exteriorScalar ω D G C u a y τ)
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

theorem exterior_jet (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (l : List (Fin C.card × Fin (h+r))) (hl : ∀ i ∈ l, Allowed (innerMarks D C) h r i) :
    Integrable (exteriorJet ω D G C u a y τ O l) (μ.prod volume) ∧
      differentiate (velocity (innerMarks D C) h t r s) l
        (O.average μ (smear ω D G C u a y τ)) 0 =
      ∫ z, exteriorJet ω D G C u a y τ O l z ∂(μ.prod volume) := by
  let ν := (volume : Measure (Spectators D C h t r s))
  have hh : ν.IsAddHaarMeasure := (spectatorsMeasure D C).1
  have hs : SFinite ν := (spectatorsMeasure D C).2
  have hij : (μ.prod ν).IsAddHaarMeasure := prod_haar μ ν inferInstance hh
  obtain ⟨g,hg',hf⟩ := observed ω D G C u a y τ hg ha ht (μ.prod ν) (shifted D C O.ρ)
    (shifted_inj D C O.ρ O.injective) (fun w => by
      change parallel D C (0 + O.ρ w.1)
      rw [zero_add]
      exact fun i j => (O.shift _ i).trans (O.shift _ j).symm)
  let F := exteriorScalar ω D G C u a y τ
  let L := evaluateAt D C O
  change Enveloped g (F ∘ L) at hf
  have he : O.average μ (smear ω D G C u a y τ) = marginal (μ.prod ν) (F ∘ L) := by
    funext x
    exact (integral_prod _ (hg'.integrable hf x)).symm
  have hp : ∀ i, 0 < frozen (G.edgeSet C) τ i := by
    intro i
    unfold frozen
    split
    · exact ht _
    · exact one_pos
  obtain ⟨v,c,_,hb⟩ := external_bound ω D G C u a ha hp
  let V := velocity (innerMarks D C) h t r s
  let U := horizontal (W × Spectators D C h t r s) V
  have hx : differentiate U l (F ∘ L) = positionWord (l.map (placed C)) F ∘ L :=
    evaluate_word D C O (hb y) l hl
  have hz : (fun z => differentiate U l (F ∘ L) (0,z)) = exteriorJet ω D G C u a y τ O l := by
    funext z
    rw [hx,Function.comp_apply]
    exact congrArg (positionWord (l.map (placed C)) F) (evaluate_origin D C O _ _)
  rw [← hz,he,word_marginal hg' hf]
  exact ⟨hg'.integrable (differentiate_test hf U l) 0,rfl⟩


end HTProof.Graph.Defect.Rim
end

module

public import HTProof.Analysis.SplitLinear
public import HTProof.Universal.DefectExteriorTest

/-!
# Detecting spectator positions by exterior differences

Section 7, U8(d). If the inner positions move together, all inner
differences are already zero. Connectivity recovers all positions
from the remaining differences and one position anywhere in the graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory SplitPositions
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

def place (h t r s : ℕ) :
    (Inside D C h t r s × Spectators D C h t r s) →L[ℝ] Positions n (h+r) (t+s) :=
  (merge D h t r s).comp (rejoin _ (takeVertex_inj C) _ (takeFree_inj D C))

theorem place_apply (z : Inside D C h t r s × Spectators D C h t r s) :
    place D C h t r s z = merge D h t r s (combine D C h t r s z) := rfl

def parallel (x : Inside D C h t r s) :=
  ∀ i j, merge (innerMarks D C) h t r s x i = merge (innerMarks D C) h t r s x j

theorem observed_zero (hg : G.Connected) (v : Fin n)
    (z : Inside D C h t r s × Spectators D C h t r s)
    (hp : parallel D C z.1)
    (hz : view G C v (h+r) (t+s) (place D C h t r s z) = 0) : z = 0 := by
  let x := place D C h t r s z
  have hv : x v = 0 := congrFun hz none
  have hm (i : Fin C.card) :
      x (innerVertex C i) = merge (innerMarks D C) h t r s z.1 i := merge_combine D C _ _ _
  have hd : G.diff x = 0 := by
    funext e
    by_cases he : e ∈ G.edgeSet C
    · obtain ⟨hs,ht⟩ := (G.mem_edgeSet C e).mp he
      obtain ⟨i,hi⟩ := (innerVertex C).surjective ⟨_,hs⟩
      obtain ⟨j,hj⟩ := (innerVertex C).surjective ⟨_,ht⟩
      rw [diff_apply,← show (innerVertex C i).val = G.src e from congrArg Subtype.val hi,
        ← show (innerVertex C j).val = G.tgt e from congrArg Subtype.val hj,hm,hm,hp i j,sub_self]
      rfl
    · exact congrFun hz (some ⟨e,Finset.mem_compl.mpr he⟩)
  have hx : x = 0 := funext fun i => (G.eq_of_diff_eq_zero hg hd i v).trans hv
  have hz' : combine D C h t r s z = 0 := by
    apply norm_le_zero_iff.mp
    exact (merge_norm D _).trans (show ‖x‖ ≤ 0 by rw [hx,norm_zero])
  apply (combine D C h t r s).injective
  rw [hz']
  exact (map_zero (rejoin (A := Space h t) (B := Space r s) _ (takeVertex_inj C) _
    (takeFree_inj D C))).symm

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

def specimen (z : Inside D C h t r s × Spectators D C h t r s) :=
  externalTest D G C u (a (place D C h t r s z))
    (place D C h t r s z,frozen (G.edgeSet C) τ) y

theorem observed (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (μ : Measure W) [μ.IsAddHaarMeasure]
    (A : E × W →L[ℝ] (Inside D C h t r s × Spectators D C h t r s))
    (hi : Function.Injective (fun w => A (0,w))) (hp : ∀ w, parallel D C (A (0,w)).1) :
    ∃ g, FibreEnvelope μ g ∧ Enveloped g (specimen D G C u a y τ ∘ A) := by
  have hf : ∀ e, 0 < frozen (G.edgeSet C) τ e := by
    intro e
    unfold frozen
    split
    · exact ht _
    · exact one_pos
  obtain ⟨v,c,hc,hb⟩ := external_bound D G C u a ha hf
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
    Enveloped 1 (smear D G C u a y τ) := by
  obtain ⟨g,hg',hf⟩ := observed D G C u a y τ hg ha ht
    (volume : Measure (Spectators D C h t r s))
    (ContinuousLinearMap.id ℝ _) (fun _ _ he => congrArg Prod.snd he)
    (fun _ i j => by change merge _ _ _ _ _ 0 i = merge _ _ _ _ _ 0 j; rw [map_zero]; rfl)
  exact hg'.enveloped hf

variable (μ : Measure W) [μ.IsAddHaarMeasure] (ρ : W →L[ℝ] Inside D C h t r s)

def shifted :
    Inside D C h t r s × (W × Spectators D C h t r s) →L[ℝ]
      (Inside D C h t r s × Spectators D C h t r s) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1 + ρ z.2.1,z.2.2)
    map_add' := by intro x y; simp; abel
    map_smul' := by intro c x; simp [smul_add] }

omit [MeasurableSpace W] [BorelSpace W] in
theorem shifted_inj (hr : Function.Injective ρ) :
    Function.Injective (fun z => shifted D C ρ (0,z)) := by
  rintro ⟨w,a⟩ ⟨v,b⟩ he
  change ((0 + ρ w,a) : Inside D C h t r s × Spectators D C h t r s) = (0 + ρ v,b) at he
  simpa [hr.eq_iff] using he

private theorem finite_prod {A B : Type} [MeasureSpace A] [MeasureSpace B]
    (_ha : SigmaFinite (volume : Measure A)) (_hb : SigmaFinite (volume : Measure B)) :
    SFinite (volume : Measure (A × B)) := inferInstance

private theorem finite_rest {k : ℕ} (i : Fin k → Fin n) :
    SigmaFinite (volume : Measure (Rest i → Space h t)) :=
  Measure.pi.sigmaFinite (fun _ : Rest i => (volume : Measure (Space h t)))

theorem average_test (hg : G.Connected) (ha : IsTestData a) (ht : ∀ e, 0 < τ e)
    (hr : Function.Injective ρ) (hp : ∀ w, parallel D C (ρ w)) :
    Enveloped 1 (fun x => ∫ w, smear D G C u a y τ (x + ρ w) ∂μ) := by
  let ν := (volume : Measure (Spectators D C h t r s))
  have hh : ν.IsAddHaarMeasure := spectatorsHaar D C
  have hs : SFinite ν := finite_prod (finite_rest (takeVertex C)) (finite_rest (takeFree D C))
  have hij : (μ.prod ν).IsAddHaarMeasure := prod_haar μ ν inferInstance hh
  obtain ⟨g,hg',hf⟩ := observed D G C u a y τ hg ha ht (μ.prod ν) (shifted D C ρ)
    (shifted_inj D C ρ hr) (fun w => by
      change parallel D C (0 + ρ w.1)
      rw [zero_add]
      exact hp _)
  have he : (fun x => ∫ w, smear D G C u a y τ (x + ρ w) ∂μ) =
      FibreEnvelope.marginal (μ.prod ν) (specimen D G C u a y τ ∘ shifted D C ρ) := by
    funext x
    exact (integral_prod _ (hg'.integrable hf x)).symm
  rw [he]
  exact hg'.enveloped hf

end HTProof.Graph.Defect
end

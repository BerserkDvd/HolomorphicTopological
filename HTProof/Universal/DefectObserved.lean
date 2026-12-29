module

public import HTProof.Analysis.MovingGaussian
public import HTProof.Universal.DefectExteriorTest
public import HTProof.Universal.DefectSmear

/-!
# Integrals over the positions of the spectators

Layer U, for section 7 of `SPEC.md`, U8(d). Let `C` be a set of vertices of a connected graph. The
other vertices are the spectators. A function of all positions *decays outside `C`*
(`DecaysOutside`) if all its derivatives are bounded by multiples of a Gaussian in the position of
one vertex and the differences along the edges which do not lie in `C`.

If the vertices in `C` have the same position, the differences along the edges in `C` are zero. The
graph is connected, so the other differences and the position of one vertex, anywhere in the graph,
determine all positions (`observed_zero`). Therefore the integral over the positions of the
spectators (`overSpectators`) and over common translations of the vertices in `C` converges
absolutely, and it is a smooth function with bounded derivatives (`DecaysOutside.average`).

This applies to the exterior test of `DefectSmear.lean`, which is made from the propagators of the
edges outside `C` and a test form (`exteriorScalar_decays`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory SplitPositions
open scoped Classical
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

/-- All vertices in `C` have the same position. -/
def parallel (x : Inside D C h t r s) :=
  ∀ i j, merge (innerMarks D C) h t r s x i = merge (innerMarks D C) h t r s x j

/-- If the vertices in `C` have the same position, and the position of the vertex `v` and the
differences along the edges outside `C` are zero, then all positions are zero. -/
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

/-- All derivatives of `F` are bounded by multiples of a Gaussian in the position of one vertex and
the differences along the edges which do not lie in `C`. -/
def DecaysOutside {H T : ℕ} (F : Positions n H T → ℂ) : Prop :=
  ∃ (v : Fin n) (c : ℝ), 0 < c ∧ Enveloped (fun x => Real.exp (-c * energy G C v x)) F

variable {G C} in
/-- A multiple of a function which decays outside `C` does so too. -/
theorem DecaysOutside.const_smul {H T : ℕ} {F : Positions n H T → ℂ} (hF : DecaysOutside G C F)
    (c : ℂ) : DecaysOutside G C (c • F) := by
  obtain ⟨v,k,hk,hb⟩ := hF
  exact ⟨v,k,hk,hb.const_mul c⟩

section Decay

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {G C} {F : Positions n (h+r) (t+s) → ℂ} (hF : DecaysOutside G C F) (hg : G.Connected)
  (μ : Measure W) [μ.IsAddHaarMeasure]

include hF hg in
/-- Let the positions be linear functions of two variables, such that the second one moves the
vertices in `C` together and determines all positions if the first one is zero. Then `F` has an
envelope which is integrable over the second variable. -/
theorem DecaysOutside.envelope
    (A : E × W →L[ℝ] (Inside D C h t r s × Spectators D C h t r s))
    (hi : Function.Injective (fun w => A (0,w))) (hp : ∀ w, parallel D C (A (0,w)).1) :
    ∃ g, FibreEnvelope μ g ∧ Enveloped g ((F ∘ place D C h t r s) ∘ A) := by
  obtain ⟨v,c,hc,hb⟩ := hF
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
  exact ⟨_,FibreEnvelope.linear μ U hc hu,hb.comp_linear L⟩

variable (C) (ρ : W →L[ℝ] Inside D C h t r s)

/-- The positions of the vertices in `C`, translated by `ρ w`, and those of the spectators. -/
def shifted :
    Inside D C h t r s × (W × Spectators D C h t r s) →L[ℝ]
      (Inside D C h t r s × Spectators D C h t r s) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1 + ρ z.2.1,z.2.2)
    map_add' := by intro x y; simp; abel
    map_smul' := by intro c x; simp [smul_add] }

omit [MeasurableSpace W] [BorelSpace W] in
/-- The translation and the positions of the spectators are determined by all positions. -/
theorem shifted_inj (hr : Function.Injective ρ) :
    Function.Injective (fun z => shifted D C ρ (0,z)) := by
  rintro ⟨w,a⟩ ⟨v,b⟩ he
  change ((0 + ρ w,a) : Inside D C h t r s × Spectators D C h t r s) = (0 + ρ v,b) at he
  simpa [hr.eq_iff] using he

variable {C ρ}
include hF hg

/-- The integral over common translations of the vertices in `C` and over the positions of the
spectators, as an integral with an integrable envelope. -/
theorem DecaysOutside.marginal (hr : Function.Injective ρ) (hp : ∀ w, parallel D C (ρ w)) :
    ∃ g, FibreEnvelope (μ.prod (volume : Measure (Spectators D C h t r s))) g ∧
      Enveloped g ((F ∘ place D C h t r s) ∘ shifted D C ρ) ∧
      (fun x => ∫ w, overSpectators D C F (x + ρ w) ∂μ) =
        FibreEnvelope.marginal (μ.prod volume) ((F ∘ place D C h t r s) ∘ shifted D C ρ) := by
  obtain ⟨g,hg',hf⟩ := hF.envelope D hg (μ.prod volume) (shifted D C ρ) (shifted_inj D C ρ hr)
    (fun w => by
      change parallel D C (0 + ρ w.1)
      rw [zero_add]
      exact hp _)
  exact ⟨g,hg',hf,funext fun x => (integral_prod _ (hg'.integrable hf x)).symm⟩

/-- **The integral over the positions of the spectators and over common translations** of the
vertices in `C` is a smooth function with bounded derivatives. -/
theorem DecaysOutside.average (hr : Function.Injective ρ) (hp : ∀ w, parallel D C (ρ w)) :
    Enveloped 1 (fun x => ∫ w, overSpectators D C F (x + ρ w) ∂μ) := by
  obtain ⟨g,hg',hf,he⟩ := hF.marginal D hg μ hr hp
  rw [he]
  exact hg'.enveloped hf

end Decay

variable (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (y : Grassmann (Dir (innerMarks D C) (G.edgeSet C).card h t r s))
  (τ : ↥(G.edgeSet C)ᶜ → ℝ)

/-- The exterior test decays outside `C`. -/
theorem exteriorScalar_decays (ha : IsTestData a) (ht : ∀ e, 0 < τ e) :
    DecaysOutside G C (exteriorScalar D G C u a y τ) := by
  obtain ⟨v,c,hc,hb⟩ := external_bound D G C u a ha (frozen_pos ht)
  exact ⟨v,c,hc,hb y⟩

end HTProof.Graph.Defect
end

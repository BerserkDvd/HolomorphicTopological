module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Concentration in relative coordinates

Layer A. Split off the last variable, then translate it so the variable with the
integrable bound stays fixed. This variable need not be the last one.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Filter Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Relative positions with a specified origin. -/
def fromOrigin (y : Fin n → E) (z : E) : Fin (n + 1) → E :=
  Fin.insertNth (α := fun _ => E) (Fin.last n) z (fun i => y i + z)

theorem fromOrigin_last (y : Fin n → E) (z : E) : fromOrigin y z (Fin.last n) = z :=
  Fin.insertNth_apply_same (α := fun _ => E) _ _ _

theorem fromOrigin_cast (y : Fin n → E) (z : E) (i : Fin n) :
    fromOrigin y z i.castSucc = y i + z := by
  rw [fromOrigin, ← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]

theorem fromOrigin_add (y : Fin n → E) (z : E) (v : Fin (n + 1)) :
    fromOrigin y z v = fromOrigin y 0 v + z := by
  refine Fin.lastCases ?_ (fun i => ?_) v
  · simp [fromOrigin_last]
  · simp [fromOrigin_cast]

theorem fromOrigin_zero (z : E) : fromOrigin (0 : Fin n → E) z = fun _ => z := by
  funext v
  refine Fin.lastCases (fromOrigin_last _ _) (fun i => ?_) v
  simp [fromOrigin_cast]

theorem continuous_fromOrigin {X : Type*} [TopologicalSpace X] {y : X → Fin n → E} {z : X → E}
    (hy : Continuous y) (hz : Continuous z) :
    Continuous fun x => fromOrigin (y x) (z x) :=
  Continuous.finInsertNth (A := fun _ => E) (Fin.last n) hz
    (continuous_pi fun i => ((continuous_apply i).comp hy).add hz)

variable [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Split Lebesgue measure into the common translation and the relative positions. -/
theorem integral_fromOrigin (F : (Fin (n + 1) → E) → ℂ) (hF : Integrable F volume) :
    ∫ x, F x = ∫ y : Fin n → E, ∫ z : E, F (fromOrigin y z) := by
  have hs : MeasurePreserving (fun p : E × (Fin n → E) =>
      (p.1, p.2 + fun _ => p.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure E)).skew_product
      (g := fun z y => y + fun _ => z)
      (show Continuous (fun p : E × (Fin n → E) => p.2 + fun _ => p.1) from
        continuous_snd.add (continuous_pi fun _ => continuous_fst)).measurable
      (.of_forall fun z => (measurePreserving_add_right volume (fun _ => z)).map_eq)
  have hp : MeasurePreserving (fun p : E × (Fin n → E) => fromOrigin p.2 p.1)
      volume volume :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E) (Fin.last n)).symm _).comp hs
  have h := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map _ volume) from
      hp.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.trans (integral_prod_symm _ (hp.integrable_comp_of_integrable hF))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integrating out a common translation gives a continuous bounded
function of relative positions. The pinned vertex need not be the origin. -/
theorem continuous_translation_average (v : Fin (n + 1))
    {f : (Fin (n + 1) → E) → ℂ} (hf : Continuous f)
    {g : E → ℝ} (hg : Integrable g volume) (hb : ∀ x, ‖f x‖ ≤ g (x v)) :
    Continuous (fun y : Fin n → E => ∫ z, f (fromOrigin y z)) ∧
    ∀ y : Fin n → E, ‖∫ z, f (fromOrigin y z)‖ ≤ ∫ z, g z := by
  let A := fun y : Fin n → E => ∫ z : E, f (fromOrigin y z)
  let B := fun (y : Fin n → E) (z : E) => f (fromOrigin y (-fromOrigin y 0 v + z))
  have hBA (y : Fin n → E) : ∫ z, B y z = A y := by
    have hp : MeasurePreserving (MeasurableEquiv.addLeft (-fromOrigin y 0 v)) volume volume :=
      measurePreserving_add_left _ _
    exact hp.integral_comp' (fun z => f (fromOrigin y z))
  have hB (y : Fin n → E) (z : E) : ‖B y z‖ ≤ g z := by
    refine (hb _).trans_eq ?_
    rw [fromOrigin_add, add_neg_cancel_left]
  have hA : Continuous A := by
    have h : A = fun y => ∫ z, B y z := funext fun y => (hBA y).symm
    rw [h]
    refine continuous_of_dominated (fun y => ?_) (fun y => .of_forall (hB y)) hg
      (.of_forall fun z => ?_)
    · exact (hf.comp (continuous_fromOrigin continuous_const
        (continuous_const.add continuous_id))).aestronglyMeasurable
    · have h0 : Continuous fun y : Fin n → E => fromOrigin y 0 v :=
        (continuous_apply v).comp (continuous_fromOrigin continuous_id continuous_const)
      exact hf.comp (continuous_fromOrigin continuous_id (h0.neg.add continuous_const))
  have hle (y : Fin n → E) : ‖A y‖ ≤ ∫ z, g z := by
    rw [← hBA]
    exact norm_integral_le_of_norm_le hg (.of_forall (hB y))
  exact ⟨hA, hle⟩

/-- A kernel fixed in rescaled relative coordinates concentrates on the diagonal.
Only one coordinate of the test needs an integrable envelope. -/
theorem tendsto_integral_fromOrigin (v : Fin (n + 1))
    {f : (Fin (n + 1) → E) → ℂ} (hf : Continuous f)
    {g : E → ℝ} (hg : Integrable g volume) (hb : ∀ x, ‖f x‖ ≤ g (x v))
    {K : (Fin n → E) → ℂ} (hK : Integrable K volume)
    (F : ℝ → (Fin (n + 1) → E) → ℂ)
    (hi : ∀ r : ℝ, 0 < r → Integrable (F r) volume)
    (he : ∀ r : ℝ, 0 < r → ∀ y z, F r (fromOrigin (r • y) z) =
      f (fromOrigin (r • y) z) * K y) :
    Tendsto (fun r : ℝ => (r ^ Module.finrank ℝ (Fin n → E))⁻¹ • ∫ x, F r x)
      (𝓝[>] 0) (𝓝 ((∫ z, f (fun _ => z)) * ∫ y, K y)) := by
  let A := fun y : Fin n → E => ∫ z : E, f (fromOrigin y z)
  obtain ⟨hA, hle⟩ : Continuous A ∧ ∀ y, ‖A y‖ ≤ ∫ z, g z :=
    continuous_translation_average v hf hg hb
  have hc : Continuous fun r : ℝ => ∫ y, A (r • y) * K y := by
    refine continuous_of_dominated (fun r =>
      (hA.comp (continuous_const_smul r)).aestronglyMeasurable.mul hK.aestronglyMeasurable)
      (fun r => .of_forall fun y => ?_) (hK.norm.const_mul (∫ z, g z))
      (.of_forall fun y => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hle _) (norm_nonneg _)
    · exact (hA.comp (continuous_id.smul continuous_const)).mul continuous_const
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ha0 : A 0 = ∫ z, f (fun _ => z) := by simp only [A, fromOrigin_zero]
  simp only [zero_smul, ha0, integral_const_mul] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have hr' : 0 < r := hr
  dsimp only
  rw [integral_fromOrigin _ (hi r hr'), ← abs_of_pos (inv_pos.mpr
    (pow_pos hr' (Module.finrank ℝ (Fin n → E)))), ← Measure.integral_comp_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [he r hr', integral_mul_const, A]

end HTProof

module

public import HTProof.Analysis.Diagonal

/-!
# Concentration of a kernel on the diagonal of a subspace

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `n+1` points move in a
space `E`, the directions along the defect, and let `Y` be the space of all normal positions. Let
`K` be an integrable function of the `n` relative positions in `E`, and `W` one of the normal
positions. Both are rescaled by `a`. **For `a → 0` the integral of `K W` against a function `f`
tends to `∫ K · ∫ W` times the integral of `f` over the common position of all points, with the
normal positions zero** (`tendsto_defect_diagonal`). It is enough that `f` is continuous and is
bounded by an integrable function of one of the points.
-/

@[expose] public section
namespace HTProof
open MeasureTheory Filter Topology
variable {n : ℕ} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  (v : Fin (n+1)) {f : (Fin (n+1) → E) × Y → ℂ} (hf : Continuous f)
  {g : E → ℝ} (hg : Integrable g volume) (hb : ∀ x y, ‖f (x,y)‖ ≤ g (x v))

include hf hg hb

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y]
  [Measure.IsAddHaarMeasure (volume : Measure Y)] in
/-- The integral over the common position of all points is a continuous function of the relative
positions and of the normal ones. -/
theorem continuous_pinned_average :
    Continuous (fun p : (Fin n → E) × Y => ∫ z, f (fromOrigin p.1 z,p.2)) := by
  let b := fun (p : (Fin n → E) × Y) (z : E) =>
    f (fromOrigin p.1 (-fromOrigin p.1 0 v + z),p.2)
  have he (p : (Fin n → E) × Y) : (∫ z, f (fromOrigin p.1 z,p.2)) = ∫ z, b p z := by
    have hp : MeasurePreserving (MeasurableEquiv.addLeft (-fromOrigin p.1 0 v)) volume volume :=
      measurePreserving_add_left _ _
    exact (hp.integral_comp' (fun z => f (fromOrigin p.1 z,p.2))).symm
  simp_rw [he]
  refine continuous_of_dominated (fun p => ?_) (fun p => .of_forall fun z => ?_) hg
    (.of_forall fun z => ?_)
  · exact (hf.comp ((continuous_fromOrigin continuous_const
      (continuous_const.add continuous_id)).prodMk continuous_const)).aestronglyMeasurable
  · unfold b
    refine (hb _ _).trans_eq ?_
    rw [fromOrigin_add,add_neg_cancel_left]
  · have hc : Continuous fun p : (Fin n → E) × Y => fromOrigin p.1 0 v :=
      (continuous_apply v).comp (continuous_fromOrigin continuous_fst continuous_const)
    exact hf.comp ((continuous_fromOrigin continuous_fst
      (hc.neg.add continuous_const)).prodMk continuous_snd)

/-- **Concentration on the diagonal of a subspace.** Let `F a` be the product of `f` and the kernels
`K` and `W`, rescaled by `a`. Its integral, divided by the power of `a` for the change of variables,
tends to `∫ K · ∫ W` times the integral of `f` over the diagonal. -/
theorem tendsto_defect_diagonal {K : (Fin n → E) → ℂ} (hK : Integrable K volume)
    {W : Y → ℂ} (hW : Integrable W volume)
    (F : ℝ → Y → (Fin (n+1) → E) → ℂ)
    (hi : ∀ a : ℝ, 0 < a → ∀ y, Integrable (F a y) volume)
    (he : ∀ a : ℝ, 0 < a → ∀ y x z, F a (a • y) (fromOrigin (a • x) z) =
      f (fromOrigin (a • x) z,a • y) * K x * W y) :
    Tendsto (fun a : ℝ => (a ^ (Module.finrank ℝ (Fin n → E) + Module.finrank ℝ Y))⁻¹ •
      ∫ y, ∫ x, F a y x) (𝓝[>] 0)
      (𝓝 (((∫ z, f (fun _ => z,0)) * ∫ x, K x) * ∫ y, W y)) := by
  let A := fun p : (Fin n → E) × Y => ∫ z, f (fromOrigin p.1 z,p.2)
  let B := fun p : ℝ × Y => ∫ x, A (p.1 • x,p.2) * K x
  have ha : Continuous A := continuous_pinned_average v hf hg hb
  have hle (x : Fin n → E) (y : Y) : ‖A (x,y)‖ ≤ ∫ z, g z :=
    (continuous_translation_average v (f := fun u => f (u,y))
      (hf.comp (continuous_id.prodMk continuous_const)) hg (fun u => hb u y)).2 x
  have hdom (p : ℝ × Y) (x) : ‖A (p.1 • x,p.2) * K x‖ ≤ (∫ z, g z) * ‖K x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hle _ _) (norm_nonneg _)
  have hbc : Continuous B := by
    refine continuous_of_dominated (fun p => ?_) (fun p => .of_forall (hdom p))
      (hK.norm.const_mul _) (.of_forall fun x => ?_)
    · exact (ha.comp ((continuous_const_smul p.1).prodMk continuous_const)).aestronglyMeasurable.mul
        hK.aestronglyMeasurable
    · exact (ha.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)).mul continuous_const
  have hc : Continuous fun a : ℝ => ∫ y, B (a,a • y) * W y := by
    refine continuous_of_dominated (fun a => ?_) (fun a => .of_forall fun y => ?_)
      (hW.norm.const_mul (∫ x, (∫ z, g z) * ‖K x‖)) (.of_forall fun y => ?_)
    · exact (hbc.comp (continuous_const.prodMk (continuous_const_smul a))).aestronglyMeasurable.mul
        hW.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_integral_le_of_norm_le (hK.norm.const_mul _) (.of_forall (hdom _))) (norm_nonneg _)
    · exact (hbc.comp (continuous_id.prodMk (continuous_id.smul continuous_const))).mul continuous_const
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : B (0,0) = (∫ z, f (fun _ => z,0)) * ∫ x, K x := by
    simp only [B,A,zero_smul,fromOrigin_zero,integral_const_mul]
  simp only [zero_smul,h0,integral_const_mul] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun a hpos => ?_)
  have hp : 0 < a := hpos
  dsimp only
  rw [pow_add,mul_inv,← smul_smul,← abs_of_pos (inv_pos.mpr
    (pow_pos hp (Module.finrank ℝ Y))),← Measure.integral_comp_smul,← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [integral_fromOrigin _ (hi a hp _),← abs_of_pos (inv_pos.mpr
    (pow_pos hp (Module.finrank ℝ (Fin n → E)))),← Measure.integral_comp_smul]
  simp only [B,A,he a hp,integral_mul_const]

end HTProof

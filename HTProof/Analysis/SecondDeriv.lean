module

public import HTProof.Analysis.FormCalculus

/-!
# Derivatives along two frames commute

Layer A of `SPEC.md`: no graph and no field appears here.

For a twice continuously differentiable function, the derivatives along directions of two
frames commute (`Frame.deriv_deriv_comm`). Hence, if a derivative `D` along a direction
annihilates the function `f` near a point, it annihilates the coefficients of the one-form
`df` at that point (`Form.mapCoeff_deriv_d_ofFun_eq_zero`), and the coefficients of an ordered
product of such one-forms (`Form.mapCoeff_deriv_list_prod_eq_zero`).
-/

@[expose] public section

namespace HTProof

namespace Frame

variable {E J J' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fréchet derivative of the derivative of a function along a direction of a frame. -/
theorem hasFDerivAt_deriv (F : Frame E J) (k : J) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (F.deriv k f)
      ((fderiv ℝ (fderiv ℝ f) x).flip (F.re k)
        + Complex.I • (fderiv ℝ (fderiv ℝ f) x).flip (F.im k)) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha : ∀ v : E, HasFDerivAt (fun q => fderiv ℝ f q v)
      ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    intro v
    have := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    simpa using this
  exact (ha (F.re k)).add ((ha (F.im k)).const_smul Complex.I)

/-- The derivatives along directions of two frames commute, for a twice continuously
differentiable function. -/
theorem deriv_deriv_comm (F : Frame E J) (F' : Frame E J') (j : J) (j' : J') {f : E → ℂ}
    {x : E} (hf : ContDiffAt ℝ 2 f x) :
    F'.deriv j' (F.deriv j f) x = F.deriv j (F'.deriv j' f) x := by
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
    fun u v => (hf.isSymmSndFDerivAt (by simp)).eq u v
  rw [Frame.deriv_of_hasFDerivAt F' j' (hasFDerivAt_deriv F j hf),
    Frame.deriv_of_hasFDerivAt F j (hasFDerivAt_deriv F' j' hf)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsymm (F'.re j') (F.re j), hsymm (F'.re j') (F.im j), hsymm (F'.im j') (F.re j),
    hsymm (F'.im j') (F.im j)]
  ring

end Frame

namespace Form

variable {E J : Type*} [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a derivative along a direction annihilates a twice continuously differentiable function
near `x`, it annihilates the coefficients of its differential at `x`. -/
theorem mapCoeff_deriv_d_ofFun_eq_zero (F F' : Frame E J) (j' : J) {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (h0 : F'.deriv j' f =ᶠ[nhds x] fun _ => 0) :
    mapCoeff (F'.deriv j') (d F (ofFun f : Form E J)) x = 0 := by
  have hd : ∀ᶠ q in nhds x, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have h1 : d F (ofFun f : Form E J) =ᶠ[nhds x] fun q => ∑ k, F.deriv k f q • Grassmann.θ k :=
    hd.mono fun q hq => d_ofFun F hq
  rw [mapCoeff_deriv_congr F' j' h1, mapCoeff_deriv_sum_smul F' j' Finset.univ _ _
    (fun k _ => (Frame.hasFDerivAt_deriv F k hf).differentiableAt)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 : F.deriv k (F'.deriv j' f) x = F.deriv k (fun _ => (0 : ℂ)) x := by
    simp only [Frame.deriv, h0.fderiv_eq]
  rw [Frame.deriv_deriv_comm F F' k j' hf, h2, Frame.deriv_const, zero_smul]

/-- An ordered product of forms with differentiable coefficients which a derivative along a
direction annihilates is annihilated by it. -/
theorem mapCoeff_deriv_list_prod_eq_zero (F' : Frame E J) (j' : J) (L : List (Form E J))
    {x : E} (h : ∀ u ∈ L, DiffAt u x ∧ mapCoeff (F'.deriv j') u x = 0) :
    DiffAt L.prod x ∧ mapCoeff (F'.deriv j') L.prod x = 0 := by
  induction L with
  | nil => exact ⟨diffAt_const 1 x, mapCoeff_deriv_const F' j' 1 x⟩
  | cons u L ih =>
    obtain ⟨hu, hu0⟩ := h u List.mem_cons_self
    obtain ⟨hL, hL0⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    rw [List.prod_cons]
    exact ⟨diffAt_mul hu hL, by
      rw [mapCoeff_deriv_mul F' j' hu hL, hu0, hL0, zero_mul, mul_zero, add_zero]⟩

end Form

end HTProof

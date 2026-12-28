module

public import HTProof.Universal.GraphProjective
public import HTProof.Analysis.Scaling

/-!
# Statement U4(c): scaling of the momenta and the shifts

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.omega_scale`: for a connected graph and `r > 0`,
`r^(H n) ω_Γ(r λ, z / r) = r^(H m) ω_Γ(λ, z)`. With `c = 1 / r` and `b₁ = m - n` this is
`ω_Γ(λ / c, c z) = c^(-H b₁) ω_Γ(λ, z)`.

The proof is the change of variables `x ↦ r x`, `t ↦ r² t`. It leaves `s = x^ℝ / √t` fixed and
multiplies `y = x̄ / t` by `1 / r`, so that the integrand at the scaled point is the integrand
with momenta `r λ` and shifts `z / r`, with the generators scaled. The dilation `t ↦ r² t` is
then removed by statement U2 (`Graph.omega_dilate`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The scaling of spacetime with a Schwinger time: `x ↦ r x`, `t ↦ r² t`. -/
noncomputable def scaleST (r : ℝ) : SpaceTime H T →L[ℝ] SpaceTime H T :=
  (r • ContinuousLinearMap.fst ℝ (Space H T) ℝ).prod
    (r ^ 2 • ContinuousLinearMap.snd ℝ (Space H T) ℝ)

@[simp] theorem scaleST_apply (r : ℝ) (q : SpaceTime H T) :
    scaleST r q = (r • q.1, r ^ 2 * q.2) := rfl

theorem yCoord_scaleST {r : ℝ} (hr : r ≠ 0) (a : Fin H) (q : SpaceTime H T) :
    yCoord a (scaleST r q) = (r : ℂ)⁻¹ * yCoord a q := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [yCoord, scaleST_apply, Prod.smul_fst, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  by_cases ht : (q.2 : ℂ) = 0
  · simp [ht]
  · field_simp

theorem sCoord_scaleST {r : ℝ} (hr : 0 < r) (b : Fin T) (q : SpaceTime H T) :
    sCoord b (scaleST r q) = sCoord b q := by
  simp only [sCoord, scaleST_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_div_mul_left _ _ hr.ne']

/-- The weight at the scaled point is the weight with the shift divided by `r`. -/
theorem weightAt_scaleST {r : ℝ} (hr : 0 < r) (z : Fin H → ℂ) (q : SpaceTime H T) :
    weightAt z (scaleST r q) = weightAt ((r : ℂ)⁻¹ • z) q := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h1 : ∀ a, ((scaleST r q).1.1 a + z a) * yCoord a (scaleST r q)
      = (q.1.1 a + ((r : ℂ)⁻¹ • z) a) * yCoord a q := fun a => by
    rw [yCoord_scaleST hr.ne']
    simp only [scaleST_apply, Prod.smul_fst, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    field_simp
  simp only [weightAt, h1, sCoord_scaleST hr]

/-- The derivative of `y^a` at the scaled point. -/
theorem yD_scaleST {r : ℝ} (hr : 0 < r) (a : Fin H) {q : SpaceTime H T} (hq : 0 < q.2) :
    (yD a (scaleST r q)).comp (scaleST r) = (r : ℂ)⁻¹ • yD a q := by
  have hq' : (scaleST r q).2 ≠ 0 := (mul_pos (pow_pos hr 2) hq).ne'
  have h1 : HasFDerivAt (fun q' : SpaceTime H T => yCoord a (scaleST r q'))
      ((yD a (scaleST r q)).comp (scaleST r)) q :=
    (hasFDerivAt_yCoord a hq').comp q (scaleST r).hasFDerivAt
  have hfun : (fun q' : SpaceTime H T => yCoord a (scaleST r q'))
      = fun q' => (r : ℂ)⁻¹ • yCoord a q' :=
    funext fun q' => by rw [yCoord_scaleST hr.ne', smul_eq_mul]
  have h2 : HasFDerivAt (fun q' : SpaceTime H T => yCoord a (scaleST r q'))
      ((r : ℂ)⁻¹ • yD a q) q := by
    rw [hfun]
    exact (hasFDerivAt_yCoord a hq.ne').const_smul ((r : ℂ)⁻¹)
  exact h1.unique h2

/-- The derivative of `s^b` at the scaled point. -/
theorem sD_scaleST {r : ℝ} (hr : 0 < r) (b : Fin T) {q : SpaceTime H T} (hq : 0 < q.2) :
    (sD b (scaleST r q)).comp (scaleST r) = sD b q := by
  have hq' : 0 < (scaleST r q).2 := mul_pos (pow_pos hr 2) hq
  have h1 : HasFDerivAt (fun q' : SpaceTime H T => sCoord b (scaleST r q'))
      ((sD b (scaleST r q)).comp (scaleST r)) q :=
    (hasFDerivAt_sCoord b hq').comp q (scaleST r).hasFDerivAt
  have hfun : (fun q' : SpaceTime H T => sCoord b (scaleST r q')) = sCoord b :=
    funext fun q' => sCoord_scaleST hr b q'
  rw [hfun] at h1
  exact h1.unique (hasFDerivAt_sCoord b hq)

/-- The scaling of positions and Schwinger times: `x ↦ r x`, `t ↦ r² t`. -/
noncomputable def scaleG (r : ℝ) : GraphSpace n m H T →L[ℝ] GraphSpace n m H T :=
  (r • ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ)).prod
    (r ^ 2 • ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ))

@[simp] theorem scaleG_apply (r : ℝ) (p : GraphSpace n m H T) :
    scaleG r p = (r • p.1, r ^ 2 • p.2) := rfl

/-- The factor by which the scaling multiplies the direction of a generator. -/
def scaleFactor (r : ℝ) (j : GraphDir n m H T) : ℝ :=
  match ofLex j with
  | Sum.inl _ => r
  | Sum.inr _ => r ^ 2

theorem scaleFactor_ne_zero {r : ℝ} (hr : r ≠ 0) (j : GraphDir n m H T) :
    scaleFactor r j ≠ 0 := by
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · exact hr
  · exact pow_ne_zero 2 hr

theorem scaleG_frame (r : ℝ) (j : GraphDir n m H T) :
    scaleG r ((graphFrame n m H T).re j) = scaleFactor r j • (graphFrame n m H T).re j
      ∧ scaleG r ((graphFrame n m H T).im j) = scaleFactor r j • (graphFrame n m H T).im j := by
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · exact ⟨Prod.ext rfl (by simp [graphFrame]), Prod.ext rfl (by simp [graphFrame])⟩
  · exact ⟨Prod.ext (by simp [graphFrame]) rfl, by simp [graphFrame]⟩

/-- The vector of the symbol of a derivative composed with the scaling. -/
theorem symVec_comp_scaleG (r : ℝ) (L : GraphSpace n m H T →L[ℝ] ℂ) (j : GraphDir n m H T) :
    (graphFrame n m H T).symVec (L.comp (scaleG r)) j
      = ((scaleFactor r j : ℝ) : ℂ) * (graphFrame n m H T).symVec L j := by
  simp only [Frame.symVec, ContinuousLinearMap.comp_apply, (scaleG_frame r j).1,
    (scaleG_frame r j).2, map_smul, Complex.real_smul]
  ring

/-- The inverse factors of the generators. -/
noncomputable def scaleInv (r : ℝ) (j : GraphDir n m H T) : ℂ :=
  ((scaleFactor r j : ℝ) : ℂ)⁻¹

theorem symVec_eq_scaleInv_mul {r : ℝ} (hr : r ≠ 0) (L : GraphSpace n m H T →L[ℝ] ℂ) :
    (graphFrame n m H T).symVec L
      = scaleInv r * (graphFrame n m H T).symVec (L.comp (scaleG r)) := by
  funext j
  have h0 : ((scaleFactor r j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scaleFactor_ne_zero hr j)
  rw [Pi.mul_apply, symVec_comp_scaleG, scaleInv, inv_mul_cancel_left₀ h0]

/-- The vectors of the one-forms along a map at the scaled point, if the map commutes with the
scalings: the vectors at the point with the generators scaled, and a factor `1 / r` for each
differential of `y`. -/
theorem vecsAlong_scaleG {r : ℝ} (hr : 0 < r) (φ : GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : φ.comp (scaleG r) = (scaleST r).comp φ) {p : GraphSpace n m H T} (hp : 0 < (φ p).2) :
    vecsAlong (graphFrame n m H T) φ (scaleG r p)
      = (List.ofFn fun a : Fin H => (r : ℂ)⁻¹
            • (scaleInv r * (graphFrame n m H T).symVec ((yD a (φ p)).comp φ)))
        ++ List.ofFn fun b : Fin T =>
            scaleInv r * (graphFrame n m H T).symVec ((sD b (φ p)).comp φ) := by
  have hpt : φ (scaleG r p) = scaleST r (φ p) := DFunLike.congr_fun hφ p
  have hy : ∀ a : Fin H, ((yD a (φ (scaleG r p))).comp φ).comp (scaleG r)
      = (r : ℂ)⁻¹ • (yD a (φ p)).comp φ := fun a => by
    rw [ContinuousLinearMap.comp_assoc, hφ, ← ContinuousLinearMap.comp_assoc, hpt,
      yD_scaleST hr a hp, ContinuousLinearMap.smul_comp]
  have hs : ∀ b : Fin T, ((sD b (φ (scaleG r p))).comp φ).comp (scaleG r)
      = (sD b (φ p)).comp φ := fun b => by
    rw [ContinuousLinearMap.comp_assoc, hφ, ← ContinuousLinearMap.comp_assoc, hpt,
      sD_scaleST hr b hp]
  unfold vecsAlong
  congr 1
  · congr 1
    funext a
    rw [symVec_eq_scaleInv_mul hr.ne', hy a, Frame.symVec_smul, mul_smul_comm]
  · congr 1
    funext b
    rw [symVec_eq_scaleInv_mul hr.ne', hs b]

/-- The propagator along a map at the scaled point. -/
theorem propagatorAlong_scaleG {r : ℝ} (hr : 0 < r)
    (φ : GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : φ.comp (scaleG r) = (scaleST r).comp φ) (z : Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : 0 < (φ p).2) :
    propagatorAlong (graphFrame n m H T) φ z (scaleG r p)
      = ((r : ℂ)⁻¹) ^ H • Grassmann.scale (scaleInv r)
          (propagatorAlong (graphFrame n m H T) φ ((r : ℂ)⁻¹ • z) p) := by
  have hpt : φ (scaleG r p) = scaleST r (φ p) := DFunLike.congr_fun hφ p
  have hp' : 0 < (φ (scaleG r p)).2 := by
    rw [hpt]
    exact mul_pos (pow_pos hr 2) hp
  rw [propagatorAlong_apply _ _ _ hp', propagatorAlong_apply _ _ _ hp, vecsAlong_scaleG hr φ hφ hp,
    hpt, weightAt_scaleST hr, map_smul, Grassmann.scale_prod]
  simp only [vecsAlong, List.map_append, List.map_ofFn, List.prod_append, Function.comp_def,
    map_smul]
  rw [Grassmann.prod_ofFn_smul, smul_mul_assoc, smul_comm]

theorem Graph.anchoredEdgeMap_comp_scaleG (G : Graph (n + 1) m) (e : Fin m) (r : ℝ) :
    (G.anchoredEdgeMap (H := H) (T := T) e).comp (scaleG r)
      = (scaleST r).comp (G.anchoredEdgeMap e) := by
  refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
  change G.anchoredDiff (r • p.1) e = r • G.anchoredDiff p.1 e
  rw [map_smul]
  rfl

theorem planeWave_scaleG (lam : Fin n → Fin H → ℂ) (r : ℝ) (p : GraphSpace n m H T) :
    planeWave lam (scaleG r p) = planeWave ((r : ℂ) • lam) p := by
  simp only [planeWave, scaleG_apply, Pi.smul_apply, Prod.smul_fst, Complex.real_smul,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The graph integrand at the scaled point: the integrand with momenta `r λ` and shifts
`z / r`, with the generators scaled, times `r^(-H m)`. -/
theorem Graph.anchoredForm_scaleG (G : Graph (n + 1) m) {r : ℝ} (hr : 0 < r)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    G.anchoredForm lam z (scaleG r p)
      = ((r : ℂ)⁻¹) ^ (H * m) • Grassmann.scale (scaleInv r)
          (G.anchoredForm ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) p) := by
  have hedge : ∀ e, propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e)
        (scaleG r p)
      = ((r : ℂ)⁻¹) ^ H • Grassmann.scale (scaleInv r)
          (propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e)
            (((r : ℂ)⁻¹ • z) e) p) := fun e =>
    propagatorAlong_scaleG hr _ (G.anchoredEdgeMap_comp_scaleG e r) (z e) (hp e)
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply, List.map_ofFn,
    Function.comp_def, hedge, planeWave_scaleG]
  rw [Grassmann.prod_ofFn_smul, ← pow_mul, map_mul, AlgHom.commutes, map_list_prod,
    List.map_ofFn, mul_smul_comm]
  rfl

theorem list_prod_map_eq_pow {J : Type*} (κ : J → ℂ) (c : ℂ) (l : List J)
    (h : ∀ j ∈ l, κ j = c) : (l.map κ).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj), pow_succ']

theorem scaleInv_posList (r : ℝ) :
    ∀ j ∈ (GraphDir.posList : List (GraphDir n m H T)), scaleInv r j = (r : ℂ)⁻¹ := by
  intro j hj
  simp only [GraphDir.posList, List.mem_flatMap, List.mem_append, List.mem_ofFn] at hj
  obtain ⟨v, -, ⟨a, rfl⟩ | ⟨b, rfl⟩⟩ := hj <;> rfl

/-- The part in the differentials of the Schwinger times after the scaling of the generators:
the dilation by `1 / r²`. -/
theorem timePart_scale (r : ℝ) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.scale (scaleInv r) a)
      = Grassmann.dilate (((r : ℂ)⁻¹) ^ 2) (timePart a) := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.scale (scaleInv r))
      = (Grassmann.dilate (((r : ℂ)⁻¹) ^ 2)).comp timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    have h1 : LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) (scaleInv r * v)
        = ((r : ℂ)⁻¹) ^ 2 • LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) v := by
      funext e
      have h2 : scaleInv r (GraphDir.time e : GraphDir n m H T) = ((r : ℂ)⁻¹) ^ 2 := by
        simp [scaleInv, scaleFactor, GraphDir.time, Sum.inrₗ, inv_pow]
      simp only [LinearMap.funLeft_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h2]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.scale_ι, timePart, ExteriorAlgebra.map_apply_ι, h1, Grassmann.dilate,
      LinearMap.smul_apply, LinearMap.id_apply]
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions after the scaling of the
generators. -/
theorem fibreMap_scale (r : ℝ) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (Grassmann.scale (scaleInv r) a)
      = ((r : ℂ)⁻¹) ^ ((H + T) * n)
        • Grassmann.dilate (((r : ℂ)⁻¹) ^ 2) (fibreMap n m H T a) := by
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_scale,
    list_prod_map_eq_pow _ _ _ (scaleInv_posList r), posList_length, map_smul, timePart_scale,
    map_smul, smul_comm]

/-- **Statement U4(c) of `SPEC.md`, for real scalings.** For a connected graph and `r > 0`,
`r^(H n) ω_Γ(r λ, z / r) = r^(H m) ω_Γ(λ, z)` where all Schwinger times are positive. -/
theorem Graph.omega_scale (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (H * n) • G.omega T ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) t
      = (r : ℂ) ^ (H * m) • G.omega T lam z t := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set N := Module.finrank ℝ (Fin n → Space H T) with hN
  have hNval : N = n * (2 * H + T) := by
    rw [hN, Module.finrank_pi_fintype]
    simp only [finrank_space, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  -- the form at the dilated times, by the change of variables `x ↦ r x`
  have hsub : (((|(r ^ N)⁻¹| : ℝ)) : ℂ) • G.omega T lam z (r ^ 2 • t)
      = (((r : ℂ)⁻¹) ^ (H * m) * ((r : ℂ)⁻¹) ^ ((H + T) * n))
        • Grassmann.dilate (((r : ℂ)⁻¹) ^ 2)
            (G.omega T ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) t) := by
    have h1 : G.omega T lam z (r ^ 2 • t)
        = Grassmann.integral volume fun x : Fin n → Space H T =>
            fibreMap n m H T (G.anchoredForm lam z (x, r ^ 2 • t)) := by
      rw [Graph.omega, fibreIntegral_eq_fibre]
      rfl
    have h2 : G.omega T ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) t
        = Grassmann.integral volume fun x : Fin n → Space H T =>
            fibreMap n m H T (G.anchoredForm ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) (x, t)) := by
      rw [Graph.omega, fibreIntegral_eq_fibre]
      rfl
    have h3 : (fun x : Fin n → Space H T =>
        fibreMap n m H T (G.anchoredForm lam z (r • x, r ^ 2 • t)))
        = fun x => (((r : ℂ)⁻¹) ^ (H * m) * ((r : ℂ)⁻¹) ^ ((H + T) * n))
            • Grassmann.dilate (((r : ℂ)⁻¹) ^ 2)
                (fibreMap n m H T
                  (G.anchoredForm ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) (x, t))) := by
      funext x
      have h4 := G.anchoredForm_scaleG hr lam z (p := (x, t)) ht
      rw [scaleG_apply] at h4
      rw [h4, map_smul, fibreMap_scale, smul_smul]
    rw [h1, ← Grassmann.integral_comp_smul volume (fun x : Fin n → Space H T =>
      fibreMap n m H T (G.anchoredForm lam z (x, r ^ 2 • t))) r, h3,
      Grassmann.integral_const_smul, Grassmann.integral_dilate, h2]
  -- the dilation of the Schwinger times is removed by U2
  have hU2 := G.omega_dilate T hG lam z ht (c := r ^ 2) (pow_pos hr 2)
  have hone : (((r ^ 2 : ℝ)) : ℂ) * ((r : ℂ)⁻¹) ^ 2 = 1 := by
    push_cast
    field_simp
  have hdil := congrArg (Grassmann.dilate (((r ^ 2 : ℝ)) : ℂ)) hsub
  rw [map_smul, map_smul, hU2, Grassmann.dilate_dilate_of_mul_eq_one hone] at hdil
  have ha : (((|(r ^ N)⁻¹| : ℝ)) : ℂ) = ((r : ℂ) ^ N)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr N))]
    push_cast
    rfl
  rw [ha] at hdil
  set c : ℂ := (r : ℂ) ^ (H * m) * (r : ℂ) ^ ((H + T) * n) * (r : ℂ) ^ (H * n) with hc
  have hcb : c * (((r : ℂ)⁻¹) ^ (H * m) * ((r : ℂ)⁻¹) ^ ((H + T) * n))
      = (r : ℂ) ^ (H * n) := by
    rw [hc, inv_pow, inv_pow]
    field_simp
  have hca : c * ((r : ℂ) ^ N)⁻¹ = (r : ℂ) ^ (H * m) := by
    rw [hc, hNval]
    field_simp
    ring
  calc (r : ℂ) ^ (H * n) • G.omega T ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) t
      = c • ((((r : ℂ)⁻¹) ^ (H * m) * ((r : ℂ)⁻¹) ^ ((H + T) * n))
          • G.omega T ((r : ℂ) • lam) ((r : ℂ)⁻¹ • z) t) := by rw [smul_smul, hcb]
    _ = c • (((r : ℂ) ^ N)⁻¹ • G.omega T lam z t) := by rw [hdil]
    _ = (r : ℂ) ^ (H * m) • G.omega T lam z t := by rw [smul_smul, hca]

end HTProof

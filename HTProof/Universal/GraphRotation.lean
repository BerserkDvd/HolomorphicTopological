module

public import HTProof.Universal.GraphScaling
public import HTProof.Analysis.LinearChange

/-!
# Statement U4(c) for complex scalings

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.omega_rot`: for `ζ` of modulus one, `ζ^(H n) ω_Γ(ζ λ, ζ̄ z) = ζ^(H m) ω_Γ(λ, z)`. The
proof is the change of variables `x^ℂ ↦ ζ x^ℂ`, which preserves the measure, multiplies
`y = x̄ / t` by `ζ̄` and leaves `s` fixed.

`Graph.omega_scale_complex`: for a connected graph and a complex `c ≠ 0`,
`c^(H n) ω_Γ(c λ, z / c) = c^(H m) ω_Γ(λ, z)`. This is statement U4(c) of `SPEC.md`; it
combines the rotation with the real scaling `Graph.omega_scale`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The rotation of the holomorphic coordinates of spacetime: `x^ℂ ↦ ζ x^ℂ`. -/
noncomputable def rotS (ζ : ℂ) : Space H T →L[ℝ] Space H T :=
  ((ζ • ContinuousLinearMap.id ℂ (Fin H → ℂ)).restrictScalars ℝ).prodMap
    (ContinuousLinearMap.id ℝ (Fin T → ℝ))

theorem rotS_apply (ζ : ℂ) (x : Space H T) : rotS ζ x = (ζ • x.1, x.2) := rfl

/-- The rotation of the holomorphic coordinates, with the Schwinger time fixed. -/
noncomputable def rotST (ζ : ℂ) : SpaceTime H T →L[ℝ] SpaceTime H T :=
  (rotS ζ).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem rotST_apply (ζ : ℂ) (q : SpaceTime H T) : rotST ζ q = ((ζ • q.1.1, q.1.2), q.2) := rfl

theorem yCoord_rotST (ζ : ℂ) (a : Fin H) (q : SpaceTime H T) :
    yCoord a (rotST ζ q) = (starRingEnd ℂ) ζ * yCoord a q := by
  simp only [yCoord, rotST_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem sCoord_rotST (ζ : ℂ) (b : Fin T) (q : SpaceTime H T) :
    sCoord b (rotST ζ q) = sCoord b q := rfl

/-- The weight at the rotated point is the weight with the shift multiplied by `ζ̄`. -/
theorem weightAt_rotST {ζ : ℂ} (hζ : ζ * (starRingEnd ℂ) ζ = 1) (z : Fin H → ℂ)
    (q : SpaceTime H T) :
    weightAt z (rotST ζ q) = weightAt ((starRingEnd ℂ) ζ • z) q := by
  have h1 : ∀ a, ((rotST ζ q).1.1 a + z a) * yCoord a (rotST ζ q)
      = (q.1.1 a + ((starRingEnd ℂ) ζ • z) a) * yCoord a q := fun a => by
    rw [yCoord_rotST]
    simp only [rotST_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (q.1.1 a * yCoord a q) * hζ
  simp only [weightAt, h1, sCoord_rotST]

/-- The derivative of `y^a` at the rotated point. -/
theorem yD_rotST (ζ : ℂ) (a : Fin H) {q : SpaceTime H T} (hq : q.2 ≠ 0) :
    (yD a (rotST ζ q)).comp (rotST ζ) = (starRingEnd ℂ) ζ • yD a q := by
  have hq' : (rotST ζ q).2 ≠ 0 := hq
  have h1 : HasFDerivAt (fun q' : SpaceTime H T => yCoord a (rotST ζ q'))
      ((yD a (rotST ζ q)).comp (rotST ζ)) q :=
    (hasFDerivAt_yCoord a hq').comp q (rotST ζ).hasFDerivAt
  have hfun : (fun q' : SpaceTime H T => yCoord a (rotST ζ q'))
      = fun q' => (starRingEnd ℂ) ζ • yCoord a q' :=
    funext fun q' => by rw [yCoord_rotST, smul_eq_mul]
  have h2 : HasFDerivAt (fun q' : SpaceTime H T => yCoord a (rotST ζ q'))
      ((starRingEnd ℂ) ζ • yD a q) q := by
    rw [hfun]
    exact (hasFDerivAt_yCoord a hq).const_smul ((starRingEnd ℂ) ζ)
  exact h1.unique h2

/-- The derivative of `s^b` at the rotated point. -/
theorem sD_rotST (ζ : ℂ) (b : Fin T) {q : SpaceTime H T} (hq : 0 < q.2) :
    (sD b (rotST ζ q)).comp (rotST ζ) = sD b q := by
  have hq' : 0 < (rotST ζ q).2 := hq
  have h1 : HasFDerivAt (fun q' : SpaceTime H T => sCoord b (rotST ζ q'))
      ((sD b (rotST ζ q)).comp (rotST ζ)) q :=
    (hasFDerivAt_sCoord b hq').comp q (rotST ζ).hasFDerivAt
  exact h1.unique (hasFDerivAt_sCoord b hq)

/-- The factor of a generator of spacetime under the rotation: `ζ̄` for `dx̄^a`, one for
`dx^ℝ_b`. -/
noncomputable def rotFactorS (ζ : ℂ) (i : Fin H ⊕ₗ Fin T) : ℂ :=
  match ofLex i with
  | Sum.inl _ => (starRingEnd ℂ) ζ
  | Sum.inr _ => 1

/-- The derivatives of the frame of spacetime after the rotation. -/
theorem frame_rotS (ζ : ℂ) (Λ : Space H T →ₗ[ℝ] ℂ) (i : Fin H ⊕ₗ Fin T) :
    Λ (rotS ζ ((frame H T).re (Sum.inlₗ i)).1) + I * Λ (rotS ζ ((frame H T).im (Sum.inlₗ i)).1)
      = rotFactorS ζ i
        * (Λ ((frame H T).re (Sum.inlₗ i)).1 + I * Λ ((frame H T).im (Sum.inlₗ i)).1) := by
  revert i
  refine Lex.rec ?_
  rintro (a | b)
  · have h1 : rotS ζ ((Pi.single a (1 / 2 : ℂ), 0) : Space H T)
        = ζ.re • ((Pi.single a (1 / 2 : ℂ), 0) : Space H T)
          + ζ.im • ((Pi.single a (I / 2 : ℂ), 0) : Space H T) := by
      refine Prod.ext (funext fun a' => ?_) (by simp [rotS_apply])
      by_cases h : a' = a
      · subst h
        simp only [rotS_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Prod.fst_add,
          Prod.smul_fst, Pi.add_apply, Complex.real_smul]
        linear_combination (-1 / 2 : ℂ) * Complex.re_add_im ζ
      · simp [rotS_apply, h]
    have h2 : rotS ζ ((Pi.single a (I / 2 : ℂ), 0) : Space H T)
        = ζ.re • ((Pi.single a (I / 2 : ℂ), 0) : Space H T)
          - ζ.im • ((Pi.single a (1 / 2 : ℂ), 0) : Space H T) := by
      refine Prod.ext (funext fun a' => ?_) (by simp [rotS_apply])
      by_cases h : a' = a
      · subst h
        simp only [rotS_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Prod.fst_sub,
          Prod.smul_fst, Pi.sub_apply, Complex.real_smul]
        linear_combination (-I / 2) * Complex.re_add_im ζ + ((ζ.im : ℂ) / 2) * Complex.I_sq
      · simp [rotS_apply, h]
    have hc : (starRingEnd ℂ) ζ = (ζ.re : ℂ) - ζ.im * I := by
      apply Complex.ext <;> simp
    change Λ (rotS ζ ((Pi.single a (1 / 2 : ℂ), 0) : Space H T))
        + I * Λ (rotS ζ ((Pi.single a (I / 2 : ℂ), 0) : Space H T))
      = (starRingEnd ℂ) ζ * (Λ ((Pi.single a (1 / 2 : ℂ), 0) : Space H T)
          + I * Λ ((Pi.single a (I / 2 : ℂ), 0) : Space H T))
    rw [h1, h2, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, hc]
    simp only [Complex.real_smul]
    linear_combination
      ((ζ.im : ℂ) * Λ ((Pi.single a (I / 2 : ℂ), 0) : Space H T)) * Complex.I_sq
  · have h1 : rotS ζ ((0, Pi.single b (1 : ℝ)) : Space H T) = (0, Pi.single b (1 : ℝ)) :=
      Prod.ext (smul_zero ζ) rfl
    change Λ (rotS ζ ((0, Pi.single b (1 : ℝ)) : Space H T)) + I * Λ (rotS ζ (0 : Space H T))
      = 1 * (Λ ((0, Pi.single b (1 : ℝ)) : Space H T) + I * Λ (0 : Space H T))
    rw [h1, map_zero, one_mul]

/-- The rotation of the holomorphic coordinates of all the positions. -/
noncomputable def rotG (ζ : ℂ) : GraphSpace n m H T →L[ℝ] GraphSpace n m H T :=
  ((ContinuousLinearMap.pi fun v : Fin n =>
      (rotS ζ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space H T) v)).comp
    (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))).prod
  (ContinuousLinearMap.snd ℝ (Fin n → Space H T) (Fin m → ℝ))

theorem rotG_apply (ζ : ℂ) (p : GraphSpace n m H T) :
    rotG ζ p = (fun v => rotS ζ (p.1 v), p.2) := rfl

theorem rotG_single (ζ : ℂ) (v : Fin n) (ξ : Space H T) :
    rotG ζ ((Pi.single v ξ, 0) : GraphSpace n m H T) = (Pi.single v (rotS ζ ξ), 0) := by
  refine Prod.ext (funext fun w => ?_) rfl
  by_cases h : w = v
  · subst h
    simp [rotG_apply]
  · simp [rotG_apply, h]

/-- The factor of a generator under the rotation: `ζ̄` for the `dx̄^a` of the vertices, one for
the other generators. -/
noncomputable def rotFactor (ζ : ℂ) (j : GraphDir n m H T) : ℂ :=
  match ofLex j with
  | Sum.inl p => rotFactorS ζ (ofLex p).2
  | Sum.inr _ => 1

/-- The vector of the symbol of a derivative composed with the rotation. -/
theorem symVec_comp_rotG (ζ : ℂ) (L : GraphSpace n m H T →L[ℝ] ℂ) (j : GraphDir n m H T) :
    (graphFrame n m H T).symVec (L.comp (rotG ζ)) j
      = rotFactor ζ j * (graphFrame n m H T).symVec L j := by
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · revert p
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    have h := frame_rotS ζ ((L : GraphSpace n m H T →ₗ[ℝ] ℂ)
      ∘ₗ LinearMap.inl ℝ (Fin n → Space H T) (Fin m → ℝ)
      ∘ₗ LinearMap.single ℝ (fun _ : Fin n => Space H T) v) i
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.single_apply,
      ContinuousLinearMap.coe_coe, ← rotG_single] at h
    exact h
  · have h1 : rotG ζ ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T) = (0, Pi.single e 1) :=
      Prod.ext (funext fun v => Prod.ext (smul_zero ζ) rfl) rfl
    change L (rotG ζ ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T))
        + I * L (rotG ζ (0 : GraphSpace n m H T))
      = 1 * (L ((0, Pi.single e (1 : ℝ)) : GraphSpace n m H T) + I * L (0 : GraphSpace n m H T))
    rw [h1, map_zero, one_mul]

/-- The inverse factors of the generators. -/
noncomputable def rotInv (ζ : ℂ) (j : GraphDir n m H T) : ℂ := (rotFactor ζ j)⁻¹

theorem rotFactor_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (j : GraphDir n m H T) : rotFactor ζ j ≠ 0 := by
  have hc : (starRingEnd ℂ) ζ ≠ 0 := (map_ne_zero _).mpr hζ
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · revert p
    refine Lex.rec ?_
    rintro ⟨v, i⟩
    revert i
    refine Lex.rec ?_
    rintro (a | b)
    · exact hc
    · exact one_ne_zero
  · exact one_ne_zero

theorem symVec_eq_rotInv_mul {ζ : ℂ} (hζ : ζ ≠ 0) (L : GraphSpace n m H T →L[ℝ] ℂ) :
    (graphFrame n m H T).symVec L
      = rotInv ζ * (graphFrame n m H T).symVec (L.comp (rotG ζ)) := by
  funext j
  rw [Pi.mul_apply, symVec_comp_rotG, rotInv, inv_mul_cancel_left₀ (rotFactor_ne_zero hζ j)]

/-- The vectors of the one-forms along a map at the rotated point, if the map commutes with
the rotations: the vectors at the point with the generators scaled, and a factor `ζ̄` for each
differential of `y`. -/
theorem vecsAlong_rotG {ζ : ℂ} (hζ : ζ ≠ 0) (φ : GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : φ.comp (rotG ζ) = (rotST ζ).comp φ) {p : GraphSpace n m H T} (hp : 0 < (φ p).2) :
    vecsAlong (graphFrame n m H T) φ (rotG ζ p)
      = (List.ofFn fun a : Fin H => (starRingEnd ℂ) ζ
            • (rotInv ζ * (graphFrame n m H T).symVec ((yD a (φ p)).comp φ)))
        ++ List.ofFn fun b : Fin T =>
            rotInv ζ * (graphFrame n m H T).symVec ((sD b (φ p)).comp φ) := by
  have hpt : φ (rotG ζ p) = rotST ζ (φ p) := DFunLike.congr_fun hφ p
  have hy : ∀ a : Fin H, ((yD a (φ (rotG ζ p))).comp φ).comp (rotG ζ)
      = (starRingEnd ℂ) ζ • (yD a (φ p)).comp φ := fun a => by
    rw [ContinuousLinearMap.comp_assoc, hφ, ← ContinuousLinearMap.comp_assoc, hpt,
      yD_rotST ζ a hp.ne', ContinuousLinearMap.smul_comp]
  have hs : ∀ b : Fin T, ((sD b (φ (rotG ζ p))).comp φ).comp (rotG ζ)
      = (sD b (φ p)).comp φ := fun b => by
    rw [ContinuousLinearMap.comp_assoc, hφ, ← ContinuousLinearMap.comp_assoc, hpt,
      sD_rotST ζ b hp]
  unfold vecsAlong
  congr 1
  · congr 1
    funext a
    rw [symVec_eq_rotInv_mul hζ, hy a, Frame.symVec_smul, mul_smul_comm]
  · congr 1
    funext b
    rw [symVec_eq_rotInv_mul hζ, hs b]

/-- The propagator along a map at the rotated point. -/
theorem propagatorAlong_rotG {ζ : ℂ} (hζ : ζ * (starRingEnd ℂ) ζ = 1)
    (φ : GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : φ.comp (rotG ζ) = (rotST ζ).comp φ) (z : Fin H → ℂ) {p : GraphSpace n m H T}
    (hp : 0 < (φ p).2) :
    propagatorAlong (graphFrame n m H T) φ z (rotG ζ p)
      = ((starRingEnd ℂ) ζ) ^ H • Grassmann.scale (rotInv ζ)
          (propagatorAlong (graphFrame n m H T) φ ((starRingEnd ℂ) ζ • z) p) := by
  have hζ0 : ζ ≠ 0 := left_ne_zero_of_mul_eq_one hζ
  have hpt : φ (rotG ζ p) = rotST ζ (φ p) := DFunLike.congr_fun hφ p
  have hp' : 0 < (φ (rotG ζ p)).2 := by
    rw [hpt]
    exact hp
  rw [propagatorAlong_apply _ _ _ hp', propagatorAlong_apply _ _ _ hp, vecsAlong_rotG hζ0 φ hφ hp,
    hpt, weightAt_rotST hζ, map_smul, Grassmann.scale_prod]
  simp only [vecsAlong, List.map_append, List.map_ofFn, List.prod_append, Function.comp_def,
    map_smul]
  rw [Grassmann.prod_ofFn_smul, smul_mul_assoc, smul_comm]

theorem anchorPos_rot (ζ : ℂ) (x : Fin n → Space H T) (v : Fin (n + 1)) :
    anchorPos n H T (fun w => rotS ζ (x w)) v = rotS ζ (anchorPos n H T x v) := by
  refine Fin.lastCases ?_ (fun u => ?_) v
  · rw [anchorPos_last, anchorPos_last, map_zero]
  · rw [anchorPos_castSucc, anchorPos_castSucc]

theorem Graph.anchoredEdgeMap_comp_rotG (G : Graph (n + 1) m) (e : Fin m) (ζ : ℂ) :
    (G.anchoredEdgeMap (H := H) (T := T) e).comp (rotG ζ)
      = (rotST ζ).comp (G.anchoredEdgeMap e) := by
  refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
  change anchorPos n H T (fun w => rotS ζ (p.1 w)) (G.src e)
      - anchorPos n H T (fun w => rotS ζ (p.1 w)) (G.tgt e)
    = rotS ζ (anchorPos n H T p.1 (G.src e) - anchorPos n H T p.1 (G.tgt e))
  rw [anchorPos_rot, anchorPos_rot, map_sub]

theorem planeWave_rotG (lam : Fin n → Fin H → ℂ) (ζ : ℂ) (p : GraphSpace n m H T) :
    planeWave lam (rotG ζ p) = planeWave (ζ • lam) p := by
  simp only [planeWave, rotG_apply, rotS_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The graph integrand at the rotated point: the integrand with momenta `ζ λ` and shifts
`ζ̄ z`, with the generators scaled, times `ζ̄^(H m)`. -/
theorem Graph.anchoredForm_rotG (G : Graph (n + 1) m) {ζ : ℂ}
    (hζ : ζ * (starRingEnd ℂ) ζ = 1) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    G.anchoredForm lam z (rotG ζ p)
      = ((starRingEnd ℂ) ζ) ^ (H * m) • Grassmann.scale (rotInv ζ)
          (G.anchoredForm (ζ • lam) ((starRingEnd ℂ) ζ • z) p) := by
  have hedge : ∀ e, propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (z e)
        (rotG ζ p)
      = ((starRingEnd ℂ) ζ) ^ H • Grassmann.scale (rotInv ζ)
          (propagatorAlong (graphFrame n m H T) (G.anchoredEdgeMap e)
            (((starRingEnd ℂ) ζ • z) e) p) := fun e =>
    propagatorAlong_rotG hζ _ (G.anchoredEdgeMap_comp_rotG e ζ) (z e) (hp e)
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply, List.map_ofFn,
    Function.comp_def, hedge, planeWave_rotG]
  rw [Grassmann.prod_ofFn_smul, ← pow_mul, map_mul, AlgHom.commutes, map_list_prod,
    List.map_ofFn, mul_smul_comm]
  rfl

/-- The product of the inverse factors of the differentials of the positions. -/
theorem prod_rotInv_posList (ζ : ℂ) :
    ((GraphDir.posList : List (GraphDir n m H T)).map (rotInv ζ)).prod
      = (((starRingEnd ℂ) ζ)⁻¹) ^ (H * n) := by
  have hblock : ∀ v : Fin n,
      (((List.ofFn fun a : Fin H => (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T))
          ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)).map (rotInv ζ)).prod
        = (((starRingEnd ℂ) ζ)⁻¹) ^ H := fun v => by
    have ha : ∀ a : Fin H, rotInv ζ (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T)
        = ((starRingEnd ℂ) ζ)⁻¹ := fun a => rfl
    have hb : ∀ b : Fin T, rotInv ζ (GraphDir.pos v (Sum.inrₗ b) : GraphDir n m H T) = 1 :=
      fun b => inv_one
    simp only [List.map_append, List.map_ofFn, List.prod_append, Function.comp_def, ha, hb,
      List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  rw [GraphDir.posList, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  have hfun : (List.prod ∘ fun v : Fin n =>
      ((List.ofFn fun a : Fin H => (GraphDir.pos v (Sum.inlₗ a) : GraphDir n m H T))
          ++ List.ofFn fun b : Fin T => GraphDir.pos v (Sum.inrₗ b)).map (rotInv ζ))
      = fun _ => (((starRingEnd ℂ) ζ)⁻¹) ^ H := funext fun v => hblock v
  rw [hfun, List.map_const', List.prod_replicate, List.length_finRange, ← pow_mul]

/-- The scaling of the generators by the inverse factors does not change the part in the
differentials of the Schwinger times. -/
theorem timePart_rot (ζ : ℂ) (a : Grassmann (GraphDir n m H T)) :
    timePart (Grassmann.scale (rotInv ζ) a) = timePart a := by
  have h : (timePart (n := n) (m := m) (H := H) (T := T)).comp (Grassmann.scale (rotInv ζ))
      = timePart := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    have h1 : LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) (rotInv ζ * v)
        = LinearMap.funLeft ℂ ℂ (GraphDir.time (n := n) (H := H) (T := T)) v := by
      funext e
      have h2 : rotInv ζ (GraphDir.time e : GraphDir n m H T) = 1 := inv_one
      simp only [LinearMap.funLeft_apply, Pi.mul_apply, h2, one_mul]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Grassmann.scale_ι, timePart, ExteriorAlgebra.map_apply_ι, h1]
  exact DFunLike.congr_fun h a

/-- The integral over the differentials of the positions after the scaling of the generators
by the inverse factors. -/
theorem fibreMap_rot (ζ : ℂ) (a : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T (Grassmann.scale (rotInv ζ) a)
      = (((starRingEnd ℂ) ζ)⁻¹) ^ (H * n) • fibreMap n m H T a := by
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_scale, prod_rotInv_posList, map_smul,
    timePart_rot, smul_comm]

/-- The rotation of the holomorphic coordinates of all the positions, as a linear map. -/
noncomputable def rotPos (ζ : ℂ) : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T) where
  toFun x v := (ζ • (x v).1, (x v).2)
  map_add' x y := by
    funext v
    refine Prod.ext ?_ rfl
    simp only [Pi.add_apply, Prod.fst_add, smul_add]
  map_smul' r x := by
    funext v
    refine Prod.ext ?_ rfl
    simp only [Pi.smul_apply, Prod.smul_fst, RingHom.id_apply]
    exact smul_comm ζ r _

theorem rotPos_apply (ζ : ℂ) (x : Fin n → Space H T) (v : Fin n) :
    rotPos ζ x v = (ζ • (x v).1, (x v).2) := rfl

/-- The complex conjugation of the holomorphic coordinates of all the positions. -/
noncomputable def conjPos : (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T) where
  toFun x v := (fun a => (starRingEnd ℂ) ((x v).1 a), (x v).2)
  map_add' x y := by
    funext v
    refine Prod.ext (funext fun a => ?_) rfl
    simp
  map_smul' r x := by
    funext v
    refine Prod.ext (funext fun a => ?_) rfl
    simp

/-- The rotation by `ζ` of modulus one has a determinant of modulus one. -/
theorem abs_det_rotPos {ζ : ℂ} (hζ : ζ * (starRingEnd ℂ) ζ = 1) :
    |LinearMap.det (rotPos (n := n) (H := H) (T := T) ζ)| = 1 := by
  refine abs_det_of_conj (rotPos ζ) (rotPos ((starRingEnd ℂ) ζ)) conjPos (fun x => ?_)
    (fun x => ?_) (fun x => ?_)
  · funext v
    refine Prod.ext (funext fun a => ?_) rfl
    simp only [rotPos_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hζ, one_mul]
  · funext v
    refine Prod.ext (funext fun a => ?_) rfl
    simp [conjPos]
  · funext v
    refine Prod.ext (funext fun a => ?_) rfl
    simp [conjPos, rotPos_apply]

/-- The rotation by `ζ` of modulus one, as a linear automorphism. -/
noncomputable def rotPosEquiv {ζ : ℂ} (hζ : ζ * (starRingEnd ℂ) ζ = 1) :
    (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T) :=
  LinearEquiv.ofLinearMap (rotPos ζ) (rotPos ((starRingEnd ℂ) ζ))
    (LinearMap.ext fun x => funext fun v => Prod.ext (funext fun a => by
      simp only [LinearMap.comp_apply, rotPos_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.id_apply]
      rw [← mul_assoc, hζ, one_mul]) rfl)
    (LinearMap.ext fun x => funext fun v => Prod.ext (funext fun a => by
      simp only [LinearMap.comp_apply, rotPos_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.id_apply]
      rw [← mul_assoc, mul_comm ((starRingEnd ℂ) ζ), hζ, one_mul]) rfl)

/-- **The rotation of the momenta and the shifts.** For `ζ` of modulus one,
`ζ^(H n) ω_Γ(ζ λ, ζ̄ z) = ζ^(H m) ω_Γ(λ, z)` where all Schwinger times are positive. -/
theorem Graph.omega_rot (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {ζ : ℂ}
    (hζ : ζ * (starRingEnd ℂ) ζ = 1) :
    ζ ^ (H * n) • G.omega T (ζ • lam) ((starRingEnd ℂ) ζ • z) t
      = ζ ^ (H * m) • G.omega T lam z t := by
  have hζ0 : ζ ≠ 0 := left_ne_zero_of_mul_eq_one hζ
  have hinv : ((starRingEnd ℂ) ζ)⁻¹ = ζ :=
    inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hζ)
  have hdet : |LinearMap.det ((rotPosEquiv (n := n) (H := H) (T := T) hζ :
      (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T)) :
      (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 := abs_det_rotPos hζ
  have h1 : ∀ lam' z', G.omega T lam' z' t
      = Grassmann.integral volume fun x : Fin n → Space H T =>
          fibreMap n m H T (G.anchoredForm lam' z' (x, t)) := fun lam' z' => by
    rw [Graph.omega, fibreIntegral_eq_fibre]
    rfl
  have h3 : (fun x : Fin n → Space H T =>
        fibreMap n m H T (G.anchoredForm lam z (rotPosEquiv hζ x, t)))
      = fun x => (((starRingEnd ℂ) ζ) ^ (H * m) * ζ ^ (H * n))
          • fibreMap n m H T (G.anchoredForm (ζ • lam) ((starRingEnd ℂ) ζ • z) (x, t)) := by
    funext x
    have h4 := G.anchoredForm_rotG hζ lam z (p := (x, t)) ht
    have hpt : ((rotPosEquiv hζ x, t) : GraphSpace n m H T) = rotG ζ (x, t) := rfl
    rw [hpt, h4, map_smul, fibreMap_rot, hinv, smul_smul]
  have hkey : G.omega T lam z t = (((starRingEnd ℂ) ζ) ^ (H * m) * ζ ^ (H * n))
      • G.omega T (ζ • lam) ((starRingEnd ℂ) ζ • z) t := by
    rw [h1 lam z, ← Grassmann.integral_comp_linearEquiv volume (rotPosEquiv hζ)
      hdet (fun x : Fin n → Space H T =>
        fibreMap n m H T (G.anchoredForm lam z (x, t))), h3, Grassmann.integral_const_smul,
      h1]
  rw [hkey, smul_smul]
  congr 1
  rw [← mul_assoc, ← mul_pow, hζ, one_pow, one_mul]

/-- **Statement U4(c) of `SPEC.md`.** For a connected graph and a complex `c ≠ 0`,
`c^(H n) ω_Γ(c λ, z / c) = c^(H m) ω_Γ(λ, z)` where all Schwinger times are positive. With
`b₁ = m - n` this is `ω_Γ(c λ, z / c) = c^(H b₁) ω_Γ(λ, z)`. -/
theorem Graph.omega_scale_complex (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {c : ℂ} (hc : c ≠ 0) :
    c ^ (H * n) • G.omega T (c • lam) (c⁻¹ • z) t = c ^ (H * m) • G.omega T lam z t := by
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hr' : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set ζ : ℂ := c * ((‖c‖ : ℝ) : ℂ)⁻¹ with hζdef
  have hcζ : c = ((‖c‖ : ℝ) : ℂ) * ζ := by
    rw [hζdef, mul_comm c, mul_inv_cancel_left₀ hr']
  have hζ : ζ * (starRingEnd ℂ) ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζdef, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hr.le, mul_inv_cancel₀ hr.ne']
    simp
  have hζ0 : ζ ≠ 0 := left_ne_zero_of_mul_eq_one hζ
  have hinv : c⁻¹ = ((‖c‖ : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) ζ := by
    rw [← inv_eq_of_mul_eq_one_right hζ, ← mul_inv, ← hcζ]
  have hlam : c • lam = ((‖c‖ : ℝ) : ℂ) • (ζ • lam) := by rw [smul_smul, ← hcζ]
  have hz : c⁻¹ • z = ((‖c‖ : ℝ) : ℂ)⁻¹ • ((starRingEnd ℂ) ζ • z) := by rw [smul_smul, ← hinv]
  have hreal := G.omega_scale T hG (ζ • lam) ((starRingEnd ℂ) ζ • z) ht hr
  have hrot := G.omega_rot T lam z ht hζ
  calc c ^ (H * n) • G.omega T (c • lam) (c⁻¹ • z) t
      = ζ ^ (H * n) • (((‖c‖ : ℝ) : ℂ) ^ (H * n)
          • G.omega T (((‖c‖ : ℝ) : ℂ) • (ζ • lam))
              (((‖c‖ : ℝ) : ℂ)⁻¹ • ((starRingEnd ℂ) ζ • z)) t) := by
        rw [smul_smul, ← mul_pow, mul_comm ζ, ← hcζ, ← hlam, ← hz]
    _ = ((‖c‖ : ℝ) : ℂ) ^ (H * m)
          • (ζ ^ (H * n) • G.omega T (ζ • lam) ((starRingEnd ℂ) ζ • z) t) := by
        rw [hreal, smul_comm]
    _ = c ^ (H * m) • G.omega T lam z t := by
        rw [hrot, smul_smul, ← mul_pow, ← hcζ]

end HTProof

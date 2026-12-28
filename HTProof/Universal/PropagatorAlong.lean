module

public import HTProof.Universal.PropagatorClosed
public import HTProof.Analysis.Wedge
public import HTProof.Analysis.PermSign

/-!
# The mixed propagator along a linear map

Layer U of `SPEC.md`. No field appears here.

For a continuous linear map `φ` into spacetime with a Schwinger time, a frame on its source and a
holomorphic shift `z`, the mixed propagator pulled back along `φ` is

  `π^(-T/2) · exp(-s·s - (x + z)·y) · ∏ₐ d(y^a) · ∏_b d(s^b)`,

where `x`, `y` and `s` are the functions of `SPEC.md`, section 1, composed with `φ`, and `d` is
the differential of the source. It is closed where the Schwinger time is positive, if the
holomorphic coordinates of `φ` are annihilated by the derivatives of the frame.
-/

@[expose] public section

namespace HTProof

open Complex

variable {H T : ℕ}

/-- The weight of the mixed propagator with a shift `z` of the holomorphic coordinates. -/
noncomputable def weightAt (z : Fin H → ℂ) (q : SpaceTime H T) : ℂ :=
  ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ)
    * exp (-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q)

/-- The derivative at `q` of the exponent of the shifted weight. -/
noncomputable def weightAtD (z : Fin H → ℂ) (q : SpaceTime H T) : SpaceTime H T →L[ℝ] ℂ :=
  -(∑ b, (sCoord b q • sD b q + sCoord b q • sD b q))
    - ∑ a, ((q.1.1 a + z a) • yD a q + yCoord a q • cx a)

/-- The derivative of the shifted weight, where `t > 0`. -/
theorem hasFDerivAt_weightAt (z : Fin H → ℂ) {q : SpaceTime H T} (hq : 0 < q.2) :
    HasFDerivAt (weightAt z) (weightAt z q • weightAtD z q) q := by
  have h1 : HasFDerivAt (fun q' : SpaceTime H T => ∑ b, sCoord b q' ^ 2)
      (∑ b, (sCoord b q • sD b q + sCoord b q • sD b q)) q := by
    refine HasFDerivAt.fun_sum fun b _ => ?_
    have hs := hasFDerivAt_sCoord b hq
    have h : HasFDerivAt (fun q' : SpaceTime H T => sCoord b q' * sCoord b q')
        (sCoord b q • sD b q + sCoord b q • sD b q) q := hs.mul hs
    have hfun : (fun q' : SpaceTime H T => sCoord b q' ^ 2)
        = fun q' => sCoord b q' * sCoord b q' := by
      funext q'
      exact pow_two _
    rw [hfun]
    exact h
  have h2 : HasFDerivAt (fun q' : SpaceTime H T => ∑ a, (q'.1.1 a + z a) * yCoord a q')
      (∑ a, ((q.1.1 a + z a) • yD a q + yCoord a q • cx a)) q := by
    refine HasFDerivAt.fun_sum fun a _ => ?_
    exact ((cx a).hasFDerivAt.add_const (z a)).mul (hasFDerivAt_yCoord a hq.ne')
  have hu : HasFDerivAt
      (fun q' : SpaceTime H T => -(∑ b, sCoord b q' ^ 2) - ∑ a, (q'.1.1 a + z a) * yCoord a q')
      (weightAtD z q) q := h1.neg.sub h2
  have h := (hu.cexp).const_mul ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ)
  have hD : ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ)
      • (exp (-(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q) • weightAtD z q)
      = weightAt z q • weightAtD z q := by
    rw [smul_smul]
    rfl
  rw [← hD]
  exact h

/-- The exponent of the shifted weight of the mixed propagator. -/
noncomputable def edgeExponent (z : Fin H → ℂ) (q : SpaceTime H T) : ℂ :=
  -(∑ b, sCoord b q ^ 2) - ∑ a, (q.1.1 a + z a) * yCoord a q

theorem weightAt_eq_exp (z : Fin H → ℂ) (q : SpaceTime H T) :
    weightAt z q = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) * exp (edgeExponent z q) := rfl

/-- The derivative of the exponent of the shifted weight, where `t > 0`. -/
theorem hasFDerivAt_edgeExponent (z : Fin H → ℂ) {q : SpaceTime H T} (hq : 0 < q.2) :
    HasFDerivAt (edgeExponent z) (weightAtD z q) q := by
  have h1 : HasFDerivAt (fun q' : SpaceTime H T => ∑ b, sCoord b q' ^ 2)
      (∑ b, (sCoord b q • sD b q + sCoord b q • sD b q)) q := by
    refine HasFDerivAt.fun_sum fun b _ => ?_
    have hs := hasFDerivAt_sCoord b hq
    have h : HasFDerivAt (fun q' : SpaceTime H T => sCoord b q' * sCoord b q')
        (sCoord b q • sD b q + sCoord b q • sD b q) q := hs.mul hs
    have hfun : (fun q' : SpaceTime H T => sCoord b q' ^ 2)
        = fun q' => sCoord b q' * sCoord b q' := by
      funext q'
      exact pow_two _
    rw [hfun]
    exact h
  have h2 : HasFDerivAt (fun q' : SpaceTime H T => ∑ a, (q'.1.1 a + z a) * yCoord a q')
      (∑ a, ((q.1.1 a + z a) • yD a q + yCoord a q • cx a)) q := by
    refine HasFDerivAt.fun_sum fun a _ => ?_
    exact ((cx a).hasFDerivAt.add_const (z a)).mul (hasFDerivAt_yCoord a hq.ne')
  exact h1.neg.sub h2

section Along

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] [Fintype J]

/-- The one-forms of the propagator along `φ`: the differentials of the functions `y^a` and
`s^b` composed with `φ`, in this order. -/
noncomputable def formsAlong (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) : List (Form E J) :=
  (List.ofFn fun a : Fin H => Form.d F (Form.ofFun fun p => yCoord a (φ p)))
    ++ List.ofFn fun b : Fin T => Form.d F (Form.ofFun fun p => sCoord b (φ p))

/-- The mixed propagator pulled back along `φ`, with the holomorphic shift `z`. -/
noncomputable def propagatorAlong (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (z : Fin H → ℂ) :
    Form E J :=
  Form.ofFun (fun p => weightAt z (φ p)) * (formsAlong F φ).prod

/-- Each one-form of the propagator along `φ` has differentiable coefficients, is the image of
a vector and is closed, where the Schwinger time is positive. -/
theorem formsAlong_facts (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) {p : E}
    (hp : 0 < (φ p).2) :
    ∀ u ∈ formsAlong F φ,
      Form.DiffAt u p ∧ (∃ v, u p = ExteriorAlgebra.ι ℂ v) ∧ Form.d F u p = 0 := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · rw [List.mem_ofFn] at h
    obtain ⟨a, rfl⟩ := h
    exact Form.d_ofFun_facts F ((contDiffAt_yCoord a hp.ne').comp p φ.contDiff.contDiffAt)
  · rw [List.mem_ofFn] at h
    obtain ⟨b, rfl⟩ := h
    exact Form.d_ofFun_facts F ((contDiffAt_sCoord b hp).comp p φ.contDiff.contDiffAt)

/-- The vectors of the one-forms of the propagator along `φ` at the point `p`: the components
in the generators of the differentials of `y^a` and `s^b`, in this order. -/
noncomputable def vecsAlong (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (p : E) :
    List (J → ℂ) :=
  (List.ofFn fun a : Fin H => F.symVec ((yD a (φ p)).comp φ))
    ++ List.ofFn fun b : Fin T => F.symVec ((sD b (φ p)).comp φ)

omit [LinearOrder J] [Fintype J] in
theorem vecsAlong_length (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (p : E) :
    (vecsAlong F φ p).length = H + T := by
  simp [vecsAlong]

/-- Where the Schwinger time is positive, the one-forms of the propagator along `φ` are the
images of the vectors `vecsAlong`. -/
theorem formsAlong_apply (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) {p : E}
    (hp : 0 < (φ p).2) :
    (formsAlong F φ).map (fun u => u p) = (vecsAlong F φ p).map (ExteriorAlgebra.ι ℂ) := by
  simp only [formsAlong, vecsAlong, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext a
    simp only [Function.comp]
    have h : Form.d F (Form.ofFun fun p' => yCoord a (φ p')) p = F.sym ((yD a (φ p)).comp φ) :=
      Form.d_ofFun_eq_sym F ((hasFDerivAt_yCoord a hp.ne').comp p φ.hasFDerivAt)
    rw [h, Frame.sym_eq_ι_symVec]
  · congr 1
    funext b
    simp only [Function.comp]
    have h : Form.d F (Form.ofFun fun p' => sCoord b (φ p')) p = F.sym ((sD b (φ p)).comp φ) :=
      Form.d_ofFun_eq_sym F ((hasFDerivAt_sCoord b hp).comp p φ.hasFDerivAt)
    rw [h, Frame.sym_eq_ι_symVec]

/-- Where the Schwinger time is positive, the propagator along `φ` is its weight times the
ordered product of the vectors `vecsAlong`. -/
theorem propagatorAlong_apply (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (z : Fin H → ℂ)
    {p : E} (hp : 0 < (φ p).2) :
    propagatorAlong F φ z p
      = weightAt z (φ p) • ((vecsAlong F φ p).map (ExteriorAlgebra.ι ℂ)).prod := by
  simp only [propagatorAlong, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply]
  rw [formsAlong_apply F φ hp, Algebra.smul_def]

/-- The ordered product of the propagators along a list of maps, where the Schwinger times are
positive: the product of the weights times the ordered product of all the vectors. -/
theorem prod_propagatorAlong_apply (F : Frame E J) {m : ℕ}
    (φ : Fin m → E →L[ℝ] SpaceTime H T) (z : Fin m → Fin H → ℂ) (l : List (Fin m)) {p : E}
    (hp : ∀ e ∈ l, 0 < (φ e p).2) :
    (l.map fun e => propagatorAlong F (φ e) (z e)).prod p
      = (l.map fun e => weightAt (z e) (φ e p)).prod
        • ((l.flatMap fun e => vecsAlong F (φ e) p).map (ExteriorAlgebra.ι ℂ)).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hp e List.mem_cons_self
    have hl : ∀ e' ∈ l, 0 < (φ e' p).2 := fun e' he' => hp e' (List.mem_cons_of_mem _ he')
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.flatMap_cons, List.map_append,
      List.prod_append]
    rw [ih hl, propagatorAlong_apply F (φ e) (z e) he, smul_mul_smul_comm]

/-- The ordered product of the propagators along a list of maps vanishes where the Schwinger
times are positive, if the vectors of some of the maps, in their order, lie in a subspace of
dimension smaller than their number. -/
theorem prod_propagatorAlong_eq_zero (F : Frame E J) {m : ℕ}
    (φ : Fin m → E →L[ℝ] SpaceTime H T) (z : Fin m → Fin H → ℂ) {l l' : List (Fin m)}
    (hsub : l'.Sublist l) {p : E} (hp : ∀ e ∈ l, 0 < (φ e p).2)
    (W : Submodule ℂ (J → ℂ)) (hW : ∀ e ∈ l', ∀ v ∈ vecsAlong F (φ e) p, v ∈ W)
    (hdim : Module.finrank ℂ W < (H + T) * l'.length) :
    (l.map fun e => propagatorAlong F (φ e) (z e)).prod p = 0 := by
  rw [prod_propagatorAlong_apply F φ z l hp]
  have hsub' : (l'.flatMap fun e => vecsAlong F (φ e) p).Sublist
      (l.flatMap fun e => vecsAlong F (φ e) p) := by
    rw [List.flatMap_def, List.flatMap_def]
    exact (hsub.map _).flatten
  have hlen : (l'.flatMap fun e => vecsAlong F (φ e) p).length = (H + T) * l'.length := by
    simp [List.length_flatMap, vecsAlong_length, mul_comm]
  rw [Grassmann.prod_map_ι_eq_zero_of_sublist hsub' W
    (fun v hv => by
      obtain ⟨e, he, hve⟩ := List.mem_flatMap.mp hv
      exact hW e he v hve) (by rw [hlen]; exact hdim), smul_zero]

/-- Two propagators along maps commute up to the sign `(-1)^(H+T)`, where the Schwinger times
are positive. -/
theorem propagatorAlong_mul_comm (F : Frame E J) (φ₁ φ₂ : E →L[ℝ] SpaceTime H T)
    (z₁ z₂ : Fin H → ℂ) {p : E} (h₁ : 0 < (φ₁ p).2) (h₂ : 0 < (φ₂ p).2) :
    propagatorAlong F φ₁ z₁ p * propagatorAlong F φ₂ z₂ p
      = (-1 : ℂ) ^ (H + T) • (propagatorAlong F φ₂ z₂ p * propagatorAlong F φ₁ z₁ p) := by
  have hsign : (-1 : ℂ) ^ ((H + T) * (H + T)) = (-1) ^ (H + T) := by
    rcases Nat.even_or_odd (H + T) with h | h
    · rw [pow_mul, h.neg_one_pow, one_pow]
    · rw [pow_mul, h.neg_one_pow, h.neg_one_pow]
  rw [propagatorAlong_apply F φ₁ z₁ h₁, propagatorAlong_apply F φ₂ z₂ h₂, smul_mul_smul_comm,
    Grassmann.prod_mul_prod_comm, vecsAlong_length, vecsAlong_length, hsign,
    smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  ring

section Comp

variable {E' J' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LinearOrder J']
  [Fintype J']

omit [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J'] in
/-- The vector of the symbol of a derivative composed with a linear map which takes the
directions of one frame to those of another: the components at the corresponding
generators. -/
theorem symVec_comp (F : Frame E J) (F' : Frame E' J') (Ψ : E →L[ℝ] E') (r : J → J')
    (hre : ∀ j, Ψ (F.re j) = F'.re (r j)) (him : ∀ j, Ψ (F.im j) = F'.im (r j))
    (L : E' →L[ℝ] ℂ) :
    F.symVec (L.comp Ψ) = LinearMap.funLeft ℂ ℂ r (F'.symVec L) := by
  funext j
  simp only [Frame.symVec, ContinuousLinearMap.comp_apply, hre, him, LinearMap.funLeft_apply]

omit [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J'] in
/-- The vectors of the one-forms along a composed map. -/
theorem vecsAlong_comp (F : Frame E J) (F' : Frame E' J') (Ψ : E →L[ℝ] E') (r : J → J')
    (hre : ∀ j, Ψ (F.re j) = F'.re (r j)) (him : ∀ j, Ψ (F.im j) = F'.im (r j))
    (φ : E' →L[ℝ] SpaceTime H T) (p : E) :
    vecsAlong F (φ.comp Ψ) p = (vecsAlong F' φ (Ψ p)).map (LinearMap.funLeft ℂ ℂ r) := by
  simp only [vecsAlong, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext a
    exact symVec_comp F F' Ψ r hre him ((yD a (φ (Ψ p))).comp φ)
  · congr 1
    funext b
    exact symVec_comp F F' Ψ r hre him ((sD b (φ (Ψ p))).comp φ)

/-- The propagator along a composed map: the propagator along the map at the image point,
with the generators relabelled. -/
theorem propagatorAlong_comp (F : Frame E J) (F' : Frame E' J') (Ψ : E →L[ℝ] E')
    (r : J → J') (hre : ∀ j, Ψ (F.re j) = F'.re (r j)) (him : ∀ j, Ψ (F.im j) = F'.im (r j))
    (φ : E' →L[ℝ] SpaceTime H T) (z : Fin H → ℂ) {p : E} (hp : 0 < (φ (Ψ p)).2) :
    propagatorAlong F (φ.comp Ψ) z p
      = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ r) (propagatorAlong F' φ z (Ψ p)) := by
  have hp' : 0 < ((φ.comp Ψ) p).2 := hp
  rw [propagatorAlong_apply F _ z hp', propagatorAlong_apply F' φ z hp,
    vecsAlong_comp F F' Ψ r hre him, map_smul, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun v _ => ?_
  simp [ExteriorAlgebra.map_apply_ι]

omit [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J'] in
/-- The vectors of the one-forms along a composed map, when a linear substitution `M` of the
generators takes the symbols of derivatives on the target to those of their composites. -/
theorem vecsAlong_comp_linear (F : Frame E J) (F' : Frame E' J') (Ψ : E →L[ℝ] E')
    (M : (J' → ℂ) →ₗ[ℂ] (J → ℂ))
    (hM : ∀ L : E' →L[ℝ] ℂ, F.symVec (L.comp Ψ) = M (F'.symVec L))
    (φ : E' →L[ℝ] SpaceTime H T) (p : E) :
    vecsAlong F (φ.comp Ψ) p = (vecsAlong F' φ (Ψ p)).map M := by
  simp only [vecsAlong, List.map_append, List.map_ofFn]
  congr 1
  · congr 1
    funext a
    exact hM ((yD a (φ (Ψ p))).comp φ)
  · congr 1
    funext b
    exact hM ((sD b (φ (Ψ p))).comp φ)

/-- The propagator along a composed map: the propagator along the map at the image point,
with the linear substitution `M` of the generators. -/
theorem propagatorAlong_comp_linear (F : Frame E J) (F' : Frame E' J') (Ψ : E →L[ℝ] E')
    (M : (J' → ℂ) →ₗ[ℂ] (J → ℂ))
    (hM : ∀ L : E' →L[ℝ] ℂ, F.symVec (L.comp Ψ) = M (F'.symVec L))
    (φ : E' →L[ℝ] SpaceTime H T) (z : Fin H → ℂ) {p : E} (hp : 0 < (φ (Ψ p)).2) :
    propagatorAlong F (φ.comp Ψ) z p
      = ExteriorAlgebra.map M (propagatorAlong F' φ z (Ψ p)) := by
  have hp' : 0 < ((φ.comp Ψ) p).2 := hp
  rw [propagatorAlong_apply F _ z hp', propagatorAlong_apply F' φ z hp,
    vecsAlong_comp_linear F F' Ψ M hM, map_smul, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun v _ => ?_
  simp [ExteriorAlgebra.map_apply_ι]

end Comp

theorem sym_comp_sum (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) {κ : Type*} (s : Finset κ)
    (L : κ → SpaceTime H T →L[ℝ] ℂ) :
    F.sym ((∑ k ∈ s, L k).comp φ) = ∑ k ∈ s, F.sym ((L k).comp φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F.sym_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ContinuousLinearMap.add_comp, F.sym_add, ih]

/-- The weight along `φ` has its logarithmic differential in the span of the one-forms, if the
holomorphic coordinates of `φ` are annihilated by the derivatives of the frame. -/
theorem weightAlong_logDiff (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (z : Fin H → ℂ) {p : E}
    (hp : 0 < (φ p).2) (hhol : ∀ a, F.sym ((cx a).comp φ) = 0) :
    Form.LogDiffIn F (Submodule.span ℂ {b | ∃ u ∈ formsAlong F φ, b = u p})
      (fun p' => weightAt z (φ p')) p := by
  have hW : HasFDerivAt (fun p' => weightAt z (φ p'))
      ((weightAt z (φ p) • weightAtD z (φ p)).comp φ) p :=
    (hasFDerivAt_weightAt z hp).comp p φ.hasFDerivAt
  have hy : ∀ a, F.sym ((yD a (φ p)).comp φ)
      ∈ Submodule.span ℂ {b | ∃ u ∈ formsAlong F φ, b = u p} := by
    intro a
    have h : Form.d F (Form.ofFun fun p' => yCoord a (φ p')) p = F.sym ((yD a (φ p)).comp φ) :=
      Form.d_ofFun_eq_sym F ((hasFDerivAt_yCoord a hp.ne').comp p φ.hasFDerivAt)
    rw [← h]
    exact Submodule.subset_span
      ⟨_, List.mem_append_left _ ((List.mem_ofFn).mpr ⟨a, rfl⟩), rfl⟩
  have hs : ∀ b, F.sym ((sD b (φ p)).comp φ)
      ∈ Submodule.span ℂ {b | ∃ u ∈ formsAlong F φ, b = u p} := by
    intro b
    have h : Form.d F (Form.ofFun fun p' => sCoord b (φ p')) p = F.sym ((sD b (φ p)).comp φ) :=
      Form.d_ofFun_eq_sym F ((hasFDerivAt_sCoord b hp).comp p φ.hasFDerivAt)
    rw [← h]
    exact Submodule.subset_span
      ⟨_, List.mem_append_right _ ((List.mem_ofFn).mpr ⟨b, rfl⟩), rfl⟩
  have hexp : F.sym ((weightAtD z (φ p)).comp φ)
      = -(∑ b, (sCoord b (φ p) • F.sym ((sD b (φ p)).comp φ)
            + sCoord b (φ p) • F.sym ((sD b (φ p)).comp φ)))
        - ∑ a, ((φ p).1.1 a + z a) • F.sym ((yD a (φ p)).comp φ) := by
    rw [weightAtD, ContinuousLinearMap.sub_comp, ContinuousLinearMap.neg_comp, F.sym_sub,
      F.sym_neg, sym_comp_sum, sym_comp_sum]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, F.sym_add,
      F.sym_smul, hhol, smul_zero, add_zero]
  refine ⟨hW.differentiableAt, F.sym ((weightAtD z (φ p)).comp φ), ?_, ?_⟩
  · rw [hexp]
    exact Submodule.sub_mem _
      (Submodule.neg_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.add_mem _ (Submodule.smul_mem _ _ (hs b)) (Submodule.smul_mem _ _ (hs b))))
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hy a))
  · rw [Form.d_ofFun_eq_sym F hW, ContinuousLinearMap.smul_comp, F.sym_smul]

/-- The mixed propagator along `φ` is closed where the Schwinger time is positive, if the
holomorphic coordinates of `φ` are annihilated by the derivatives of the frame. -/
theorem propagatorAlong_closed (F : Frame E J) (φ : E →L[ℝ] SpaceTime H T) (z : Fin H → ℂ)
    {p : E} (hp : 0 < (φ p).2) (hhol : ∀ a, F.sym ((cx a).comp φ) = 0) :
    Form.d F (propagatorAlong F φ z) p = 0 := by
  have hW := weightAlong_logDiff F φ z hp hhol
  exact Form.closed_of_span F (formsAlong F φ) (formsAlong_facts F φ hp) hW.1 hW.d_mem

/-- A function times the ordered product of mixed propagators along a family of linear maps is
the function times the product of the weights, times the ordered product of all the one-forms. -/
theorem prodAlong_eq (F : Frame E J) {m : ℕ} (φ : Fin m → E →L[ℝ] SpaceTime H T)
    (z : Fin m → Fin H → ℂ) (w0 : E → ℂ) :
    Form.ofFun w0 * (List.ofFn fun e => propagatorAlong F (φ e) (z e)).prod
      = Form.ofFun (fun q => w0 q * ∏ e, weightAt (z e) (φ e q))
        * (List.ofFn fun e => formsAlong F (φ e)).flatten.prod := by
  have h1 := Form.prod_ofFn_ofFun_mul (J := J)
    (fun e (q : E) => weightAt (z e) (φ e q)) (fun e => (formsAlong F (φ e)).prod)
  have h2 : (List.ofFn fun e => formsAlong F (φ e)).flatten.prod
      = (List.ofFn fun e => (formsAlong F (φ e)).prod).prod := by
    rw [List.prod_flatten, List.map_ofFn]
    rfl
  unfold propagatorAlong
  rw [h1, h2, ← mul_assoc]
  congr 1
  funext q
  simp [Form.ofFun, map_mul]

/-- The ordered product of mixed propagators along a family of linear maps is the product of
the weights times the ordered product of all the one-forms. -/
theorem prodAlong_eq' (F : Frame E J) {m : ℕ} (φ : Fin m → E →L[ℝ] SpaceTime H T)
    (z : Fin m → Fin H → ℂ) :
    (List.ofFn fun e => propagatorAlong F (φ e) (z e)).prod
      = Form.ofFun (fun q => ∏ e, weightAt (z e) (φ e q))
        * (List.ofFn fun e => formsAlong F (φ e)).flatten.prod := by
  have h := prodAlong_eq F φ z (fun _ => 1)
  have h1 : (Form.ofFun (fun _ : E => (1 : ℂ)) : Form E J) = 1 := by
    funext x
    simp [Form.ofFun]
  rw [h1, one_mul] at h
  simpa only [one_mul] using h

/-- A function with vanishing differential times the ordered product of mixed propagators along
a family of linear maps is closed, where all Schwinger times are positive and the holomorphic
coordinates of the maps are annihilated by the derivatives of the frame. The function `w0` is
asked to have its logarithmic differential in every submodule, which holds when its differential
vanishes. -/
theorem prodAlong_closed (F : Frame E J) {m : ℕ} (φ : Fin m → E →L[ℝ] SpaceTime H T)
    (z : Fin m → Fin H → ℂ) (w0 : E → ℂ) {p : E} (hp : ∀ e, 0 < (φ e p).2)
    (hhol : ∀ e a, F.sym ((cx a).comp (φ e)) = 0)
    (hw0 : ∀ S : Submodule ℂ (Grassmann J), Form.LogDiffIn F S w0 p) :
    Form.d F (Form.ofFun w0 * (List.ofFn fun e => propagatorAlong F (φ e) (z e)).prod) p
      = 0 := by
  set L : List (Form E J) := (List.ofFn fun e => formsAlong F (φ e)).flatten with hLdef
  set S := Submodule.span ℂ {b | ∃ u ∈ L, b = u p} with hS
  have hform : Form.ofFun w0 * (List.ofFn fun e => propagatorAlong F (φ e) (z e)).prod
      = Form.ofFun (fun q => w0 q * ∏ e, weightAt (z e) (φ e q)) * L.prod :=
    prodAlong_eq F φ z w0
  have hL : ∀ u ∈ L, Form.DiffAt u p ∧ (∃ v, u p = ExteriorAlgebra.ι ℂ v)
      ∧ Form.d F u p = 0 := by
    intro u hu
    obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    rw [List.mem_ofFn] at hl
    obtain ⟨e, rfl⟩ := hl
    exact formsAlong_facts F (φ e) (hp e) u hul
  have hw : ∀ e, Form.LogDiffIn F S (fun q => weightAt (z e) (φ e q)) p := by
    intro e
    obtain ⟨hd, η, hη, he⟩ := weightAlong_logDiff F (φ e) (z e) (hp e) (hhol e)
    refine ⟨hd, η, ?_, he⟩
    refine Submodule.span_mono ?_ hη
    rintro b ⟨u, hu, rfl⟩
    exact ⟨u, List.mem_flatten.mpr ⟨_, (List.mem_ofFn).mpr ⟨e, rfl⟩, hu⟩, rfl⟩
  have hW := (hw0 S).mul (Form.LogDiffIn.prod _ hw)
  rw [hform]
  exact Form.closed_of_span F L hL hW.1 hW.d_mem

end Along

/-- Along the identity and without shift, the propagator along a map is the mixed propagator of
`HTProof.Universal.Propagator`, where `t > 0`. -/
theorem propagatorAlong_id {p : SpaceTime H T} (hp : 0 < p.2) :
    propagatorAlong (frame H T) (ContinuousLinearMap.id ℝ (SpaceTime H T)) 0 p = propagator p := by
  have hw : weightAt (0 : Fin H → ℂ) p = propagatorWeight p := by
    simp [weightAt, propagatorWeight]
  have hy : ∀ a, Form.d (frame H T)
      (Form.ofFun fun q => yCoord a ((ContinuousLinearMap.id ℝ (SpaceTime H T)) q)) p
      = dy a p := fun a => d_yCoord a hp.ne'
  have hs : ∀ b, Form.d (frame H T)
      (Form.ofFun fun q => sCoord b ((ContinuousLinearMap.id ℝ (SpaceTime H T)) q)) p
      = ds b p := fun b => d_sCoord b hp
  simp only [propagatorAlong, formsAlong, Pi.mul_apply, Form.ofFun, Pi.list_prod_apply,
    List.prod_append, List.map_ofFn, Function.comp_def, hy, hs, propagator, Algebra.smul_def]
  rw [← hw]
  rfl

end HTProof

module

public import HTProof.Universal.GraphScaling
public import HTProof.Analysis.SecondDeriv
public import HTProof.Analysis.ExpShift

/-!
# Statement U4(b): shifts along the direction of a vertex

Layer U of `SPEC.md`, section 3.3. No field appears here.

For a vertex `v` other than the last and a holomorphic direction `a`, let `δ` be the shift
direction with `δ_e = ± 1` in the direction `a` for the edges which leave or enter `v`.
`Graph.omega_shift`: for a connected graph, `ω_Γ(λ, z + w δ) = exp(-λ_v^a w) ω_Γ(λ, z)` for
every complex `w`. Its derivative at `w = 0` is statement U4(b) (`Graph.u4b`). The last vertex
is at the origin and carries `-∑_v λ_v`; its shift direction is minus the sum of the others, so
its statement follows (`Graph.omega_shift_last`, `Graph.u4b_last`).

The shift multiplies the integrand by `exp(-w g)`, where `g` is the sum of the functions
`± y^a` of the edges at `v`. The derivative of the integral in `w` is the integral of
`(λ_v^a - g)` times the integrand, and this is the derivative of the integrand along the
holomorphic coordinate `x^a` of the vertex `v`, whose integral vanishes.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The holomorphic direction `x^a` of spacetime, as a frame with one generator. Its
derivative is twice the Wirtinger derivative `∂/∂x^a`. -/
noncomputable def stHol (a : Fin H) : Frame (SpaceTime H T) Unit where
  re _ := ((Pi.single a 1, 0), 0)
  im _ := ((Pi.single a (-I), 0), 0)

theorem stHol_symVec_cx (a a' : Fin H) :
    (stHol (T := T) a).symVec (cx a') () = if a' = a then 2 else 0 := by
  simp only [Frame.symVec, stHol, cx_apply, Pi.single_apply]
  split_ifs with h
  · linear_combination (-1 : ℂ) * Complex.I_sq
  · simp

theorem stHol_symVec_cxbar (a a' : Fin H) : (stHol (T := T) a).symVec (cxbar a') () = 0 := by
  simp only [Frame.symVec, stHol, cxbar_apply, Pi.single_apply]
  split_ifs with h
  · simp only [map_one, map_neg, Complex.conj_I]
    linear_combination Complex.I_sq
  · simp

theorem stHol_symVec_cr (a : Fin H) (b : Fin T) : (stHol (T := T) a).symVec (cr b) () = 0 := by
  simp [Frame.symVec, stHol]

theorem stHol_symVec_ct (a : Fin H) :
    (stHol (T := T) a).symVec (ct : SpaceTime H T →L[ℝ] ℂ) () = 0 := by
  simp [Frame.symVec, stHol]

theorem stHol_symVec_yD (a a' : Fin H) (q : SpaceTime H T) :
    (stHol a).symVec (yD a' q) () = 0 := by
  rw [yD, Frame.symVec_add, Frame.symVec_smul, Frame.symVec_smul, Frame.symVec_smul]
  simp [stHol_symVec_ct, stHol_symVec_cxbar]

theorem stHol_symVec_sD (a : Fin H) (b : Fin T) (q : SpaceTime H T) :
    (stHol a).symVec (sD b q) () = 0 := by
  rw [sD, Frame.symVec_add, Frame.symVec_smul, Frame.symVec_smul, Frame.symVec_smul]
  simp [stHol_symVec_ct, stHol_symVec_cr]

/-- The holomorphic derivative of the exponent of the weight is `-y^a`, up to the factor
two. -/
theorem stHol_symVec_weightAtD (a : Fin H) (z : Fin H → ℂ) (q : SpaceTime H T) :
    (stHol a).symVec (weightAtD z q) () = -(2 * yCoord a q) := by
  rw [weightAtD, Frame.symVec_sub, Frame.symVec_neg, Frame.symVec_sum, Frame.symVec_sum]
  simp only [Frame.symVec_add, Frame.symVec_smul, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, stHol_symVec_sD, stHol_symVec_yD, stHol_symVec_cx, smul_eq_mul,
    mul_zero, add_zero, Finset.sum_const_zero, neg_zero, zero_sub, zero_add, mul_ite,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The incidence of the edge `e` at the vertex `v` other than the last: `1` if it leaves `v`,
`-1` if it enters `v`, `0` otherwise. -/
def Graph.incidence (G : Graph (n + 1) m) (e : Fin m) (v : Fin n) : ℝ :=
  (if G.src e = Fin.castSucc v then 1 else 0) - (if G.tgt e = Fin.castSucc v then 1 else 0)

theorem anchorPos_single (v : Fin n) (w : Space H T) (u : Fin (n + 1)) :
    anchorPos n H T (Pi.single v w) u = if u = Fin.castSucc v then w else 0 := by
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · have h : Fin.last n ≠ Fin.castSucc v := (Fin.castSucc_lt_last v).ne'
    simp [anchorPos_last, h]
  · rw [anchorPos_castSucc]
    by_cases h : u' = v
    · subst h
      simp
    · have h' : Fin.castSucc u' ≠ Fin.castSucc v := fun h'' =>
        h (Fin.castSucc_injective _ h'')
      simp [h, h']

theorem Graph.anchoredEdgeMap_single (G : Graph (n + 1) m) (e : Fin m) (v : Fin n)
    (w : Space H T) :
    G.anchoredEdgeMap e ((Pi.single v w, 0) : GraphSpace n m H T)
      = (G.incidence e v • w, 0) := by
  refine Prod.ext ?_ rfl
  change anchorPos n H T (Pi.single v w) (G.src e) - anchorPos n H T (Pi.single v w) (G.tgt e)
    = G.incidence e v • w
  rw [anchorPos_single, anchorPos_single, Graph.incidence]
  split_ifs <;> simp

/-- The holomorphic direction `x^a` of the vertex `v`, as a constant frame on the positions and
Schwinger times. Its derivative is twice the Wirtinger derivative. -/
noncomputable def holFrame (v : Fin n) (a : Fin H) :
    Frame (GraphSpace n m H T) (GraphDir n m H T) where
  re _ := (Pi.single v (Pi.single a 1, 0), 0)
  im _ := (Pi.single v (Pi.single a (-I), 0), 0)

/-- The holomorphic derivative at a vertex of a function along an edge: the incidence of the
edge times the holomorphic derivative on spacetime. -/
theorem Graph.holFrame_symVec_comp (G : Graph (n + 1) m) (e : Fin m) (v : Fin n) (a : Fin H)
    (L : SpaceTime H T →L[ℝ] ℂ) (j : GraphDir n m H T) :
    (holFrame v a).symVec (L.comp (G.anchoredEdgeMap e)) j
      = (G.incidence e v : ℂ) * (stHol a).symVec L () := by
  have h1 : ∀ w : Space H T, L (G.incidence e v • w, 0)
      = (G.incidence e v : ℂ) * L (w, 0) := fun w => by
    have h : ((G.incidence e v • w, (0 : ℝ)) : SpaceTime H T)
        = G.incidence e v • ((w, 0) : SpaceTime H T) := by simp
    rw [h, map_smul, Complex.real_smul]
  simp only [Frame.symVec, holFrame, stHol, ContinuousLinearMap.comp_apply,
    G.anchoredEdgeMap_single, h1]
  ring

theorem holFrame_symVec_posCoord (v v' : Fin n) (a a' : Fin H) (j : GraphDir n m H T) :
    (holFrame v a).symVec (posCoord v' a') j = if v' = v ∧ a' = a then 2 else 0 := by
  simp only [Frame.symVec, holFrame, posCoord_apply]
  by_cases hv : v' = v
  · subst hv
    by_cases ha : a' = a
    · subst ha
      simp only [Pi.single_eq_same, and_self, ↓reduceIte]
      linear_combination (-1 : ℂ) * Complex.I_sq
    · simp [ha]
  · simp [hv]

/-- The holomorphic derivative at a vertex of the function `y` along an edge vanishes. -/
theorem Graph.holDeriv_yCoord (G : Graph (n + 1) m) (e : Fin m) (v : Fin n) (a a' : Fin H)
    (j : GraphDir n m H T) {p : GraphSpace n m H T} (hp : 0 < p.2 e) :
    (holFrame v a).deriv j (fun p' : GraphSpace n m H T => yCoord a' (G.anchoredEdgeMap e p')) p
      = 0 := by
  have h : HasFDerivAt (fun p' : GraphSpace n m H T => yCoord a' (G.anchoredEdgeMap e p'))
      ((yD a' (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e)) p :=
    (hasFDerivAt_yCoord a' (p := G.anchoredEdgeMap e p) hp.ne').comp p
      (G.anchoredEdgeMap e).hasFDerivAt
  rw [Frame.deriv_eq_symVec, h.fderiv, G.holFrame_symVec_comp, stHol_symVec_yD, mul_zero]

/-- The holomorphic derivative at a vertex of the function `s` along an edge vanishes. -/
theorem Graph.holDeriv_sCoord (G : Graph (n + 1) m) (e : Fin m) (v : Fin n) (a : Fin H)
    (b : Fin T) (j : GraphDir n m H T) {p : GraphSpace n m H T} (hp : 0 < p.2 e) :
    (holFrame v a).deriv j (fun p' : GraphSpace n m H T => sCoord b (G.anchoredEdgeMap e p')) p
      = 0 := by
  have h : HasFDerivAt (fun p' : GraphSpace n m H T => sCoord b (G.anchoredEdgeMap e p'))
      ((sD b (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e)) p :=
    (hasFDerivAt_sCoord b (p := G.anchoredEdgeMap e p) hp).comp p
      (G.anchoredEdgeMap e).hasFDerivAt
  rw [Frame.deriv_eq_symVec, h.fderiv, G.holFrame_symVec_comp, stHol_symVec_sD, mul_zero]

theorem isOpen_time_pos (e : Fin m) : IsOpen {p : GraphSpace n m H T | 0 < p.2 e} :=
  isOpen_lt continuous_const ((continuous_apply e).comp continuous_snd)

/-- The ordered product of the one-forms of all the edges. -/
noncomputable def Graph.anchoredForms (G : Graph (n + 1) m) :
    Form (GraphSpace n m H T) (GraphDir n m H T) :=
  (List.ofFn fun e => formsAlong (graphFrame n m H T) (G.anchoredEdgeMap e)).flatten.prod

/-- The graph integrand is its weight times the ordered product of the one-forms. -/
theorem Graph.anchoredForm_eq_smul (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) :
    G.anchoredForm lam z p = G.anchoredWeight lam z p • G.anchoredForms p := by
  have h := congrFun (prodAlong_eq (graphFrame n m H T)
    (fun e => G.anchoredEdgeMap (H := H) (T := T) e) z (planeWave lam)) p
  rw [Graph.anchoredForm, h, Pi.mul_apply, Algebra.smul_def]
  rfl

theorem Graph.polyCoeff_anchoredForms (G : Graph (n + 1) m) :
    Form.PolyCoeff (posTimes m) (G.anchoredForms (H := H) (T := T)) := by
  refine Form.PolyCoeff.list_prod _ fun u hu => ?_
  obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
  rw [List.mem_ofFn] at hl
  obtain ⟨e, rfl⟩ := hl
  exact polyCoeff_formsAlong (G.anchoredEdgeMap e) e (fun p => rfl) u hul

/-- The holomorphic derivative at a vertex annihilates the product of the one-forms. -/
theorem Graph.holDeriv_anchoredForms (G : Graph (n + 1) m) (v : Fin n) (a : Fin H)
    (j : GraphDir n m H T) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    Form.DiffAt (G.anchoredForms (H := H) (T := T)) p
      ∧ Form.mapCoeff ((holFrame v a).deriv j) G.anchoredForms p = 0 := by
  refine Form.mapCoeff_deriv_list_prod_eq_zero (holFrame v a) j _ fun u hu => ?_
  obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
  rw [List.mem_ofFn] at hl
  obtain ⟨e, rfl⟩ := hl
  refine ⟨(formsAlong_facts _ _ (hp e) u hul).1, ?_⟩
  rcases List.mem_append.mp hul with h | h
  · rw [List.mem_ofFn] at h
    obtain ⟨a', rfl⟩ := h
    refine Form.mapCoeff_deriv_d_ofFun_eq_zero _ _ j
      ((contDiffAt_yCoord a' (hp e).ne').comp p (G.anchoredEdgeMap e).contDiff.contDiffAt) ?_
    filter_upwards [(isOpen_time_pos e).mem_nhds (hp e)] with p' hp'
      using G.holDeriv_yCoord e v a a' j hp'
  · rw [List.mem_ofFn] at h
    obtain ⟨b, rfl⟩ := h
    refine Form.mapCoeff_deriv_d_ofFun_eq_zero _ _ j
      ((contDiffAt_sCoord b (hp e)).comp p (G.anchoredEdgeMap e).contDiff.contDiffAt) ?_
    filter_upwards [(isOpen_time_pos e).mem_nhds (hp e)] with p' hp'
      using G.holDeriv_sCoord e v a b j hp'

/-- The function `g`: the sum over the edges at the vertex `v` of `± y^a`. -/
noncomputable def Graph.shiftFun (G : Graph (n + 1) m) (v : Fin n) (a : Fin H)
    (p : GraphSpace n m H T) : ℂ :=
  ∑ e, (G.incidence e v : ℂ) * yCoord a (G.anchoredEdgeMap e p)

theorem Graph.poly1_shiftFun (G : Graph (n + 1) m) (v : Fin n) (a : Fin H) :
    Poly1 (posTimes m) (G.shiftFun (H := H) (T := T) v a) :=
  Poly1.sum _ _ fun e _ =>
    (poly2_yCoord (G.anchoredEdgeMap e) e (fun _ => rfl) a).1.const_mul _

/-- The holomorphic derivative at the vertex of the function `g` vanishes. -/
theorem Graph.holDeriv_shiftFun (G : Graph (n + 1) m) (v : Fin n) (a : Fin H)
    (j : GraphDir n m H T) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    (holFrame v a).deriv j (G.shiftFun v a) p = 0 := by
  have hd : ∀ e, DifferentiableAt ℝ
      (fun p' : GraphSpace n m H T => yCoord a (G.anchoredEdgeMap e p')) p := fun e =>
    ((hasFDerivAt_yCoord a (p := G.anchoredEdgeMap e p) (hp e).ne').comp p
      (G.anchoredEdgeMap e).hasFDerivAt).differentiableAt
  change (holFrame v a).deriv j (fun p' : GraphSpace n m H T =>
    ∑ e, (G.incidence e v : ℂ) * yCoord a (G.anchoredEdgeMap e p')) p = 0
  rw [Frame.deriv_sum _ _ _ _ fun e _ => (hd e).const_mul _]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Frame.deriv_mul _ _ (differentiableAt_const _) (hd e), Frame.deriv_const,
    G.holDeriv_yCoord e v a a j (hp e), zero_mul, mul_zero, add_zero]

/-- The holomorphic derivative at the vertex of the exponent of the weight:
`2 (λ_v^a - g)`. -/
theorem Graph.holDeriv_anchoredExponent (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) (j : GraphDir n m H T)
    {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    (holFrame v a).deriv j (G.anchoredExponent lam z) p
      = 2 * (lam v a - G.shiftFun v a p) := by
  have h1 : HasFDerivAt (fun q : GraphSpace n m H T => ∑ v', ∑ a', lam v' a' * (q.1 v').1 a')
      (∑ v', ∑ a', lam v' a' • (posCoord v' a' : GraphSpace n m H T →L[ℝ] ℂ)) p := by
    refine HasFDerivAt.fun_sum fun v' _ => HasFDerivAt.fun_sum fun a' _ => ?_
    exact (posCoord v' a').hasFDerivAt.const_mul (lam v' a')
  have h2 : HasFDerivAt
      (fun q : GraphSpace n m H T => exponentSum (fun e => G.anchoredEdgeMap e) z q)
      (∑ e, (weightAtD (z e) (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e)) p := by
    refine HasFDerivAt.fun_sum fun e _ => ?_
    exact (hasFDerivAt_edgeExponent (z e) (q := G.anchoredEdgeMap e p) (hp e)).comp p
      (G.anchoredEdgeMap e).hasFDerivAt
  have h : HasFDerivAt (fun q : GraphSpace n m H T =>
      (∑ v', ∑ a', lam v' a' * (q.1 v').1 a') + exponentSum (fun e => G.anchoredEdgeMap e) z q)
      ((∑ v', ∑ a', lam v' a' • (posCoord v' a' : GraphSpace n m H T →L[ℝ] ℂ))
        + ∑ e, (weightAtD (z e) (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e)) p :=
    h1.add h2
  have hfun : G.anchoredExponent (H := H) (T := T) lam z
      = fun q : GraphSpace n m H T => (∑ v', ∑ a', lam v' a' * (q.1 v').1 a')
          + exponentSum (fun e => G.anchoredEdgeMap e) z q := rfl
  rw [hfun, Frame.deriv_eq_symVec, h.fderiv, Frame.symVec_add, Frame.symVec_sum,
    Frame.symVec_sum]
  simp only [Frame.symVec_sum, Frame.symVec_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    holFrame_symVec_posCoord, G.holFrame_symVec_comp, stHol_symVec_weightAtD, smul_eq_mul,
    Graph.shiftFun]
  have hsum : ∑ v' : Fin n, ∑ a' : Fin H, lam v' a' * (if v' = v ∧ a' = a then (2 : ℂ) else 0)
      = 2 * lam v a := by
    rw [Finset.sum_eq_single v, Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro a' _ ha'
      simp [ha']
    · intro h
      exact absurd (Finset.mem_univ a) h
    · intro v' _ hv'
      simp [hv']
    · intro h
      exact absurd (Finset.mem_univ v) h
  rw [hsum, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The weight with the shift moved by `c` in the direction `a`. -/
theorem weightAt_add_smul_single (z : Fin H → ℂ) (c : ℂ) (a : Fin H) (q : SpaceTime H T) :
    weightAt (z + c • (Pi.single a 1 : Fin H → ℂ)) q
      = weightAt z q * exp (-(c * yCoord a q)) := by
  have h : ∀ a', (q.1.1 a' + (z + c • (Pi.single a 1 : Fin H → ℂ)) a') * yCoord a' q
      = (q.1.1 a' + z a') * yCoord a' q + (if a' = a then c * yCoord a q else 0) := fun a' => by
    by_cases ha : a' = a
    · subst ha
      simp
      ring
    · simp [ha]
  simp only [weightAt, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The shift direction of the vertex `v` in the holomorphic direction `a`: the edges which
leave `v` are shifted by `+1` and those which enter `v` by `-1`. -/
noncomputable def Graph.shiftDir (G : Graph (n + 1) m) (v : Fin n) (a : Fin H) :
    Fin m → Fin H → ℂ :=
  fun e => (G.incidence e v : ℂ) • (Pi.single a 1 : Fin H → ℂ)

theorem Graph.anchoredWeight_shift (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) (w : ℂ) (p : GraphSpace n m H T) :
    G.anchoredWeight lam (z + w • G.shiftDir v a) p
      = G.anchoredWeight lam z p * exp (-(w * G.shiftFun v a p)) := by
  have h : ∀ e, weightAt ((z + w • G.shiftDir v a) e) (G.anchoredEdgeMap e p)
      = weightAt (z e) (G.anchoredEdgeMap e p)
        * exp (-(w * ((G.incidence e v : ℂ) * yCoord a (G.anchoredEdgeMap e p)))) := fun e => by
    have h1 : (z + w • G.shiftDir v a) e
        = z e + (w * (G.incidence e v : ℂ)) • (Pi.single a 1 : Fin H → ℂ) := by
      show z e + w • ((G.incidence e v : ℂ) • (Pi.single a 1 : Fin H → ℂ)) = _
      rw [smul_smul]
    rw [h1, weightAt_add_smul_single, mul_assoc]
  simp only [Graph.anchoredWeight, h, Finset.prod_mul_distrib, Graph.shiftFun]
  rw [← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, mul_assoc]

/-- The shift along the direction of a vertex multiplies the graph integrand by `exp(-w g)`. -/
theorem Graph.anchoredForm_shift (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) (w : ℂ) (p : GraphSpace n m H T) :
    G.anchoredForm lam (z + w • G.shiftDir v a) p
      = exp (-(w * G.shiftFun v a p)) • G.anchoredForm lam z p := by
  rw [G.anchoredForm_eq_smul, G.anchoredForm_eq_smul, G.anchoredWeight_shift, smul_smul,
    mul_comm]

theorem norm_yCoord_le (a : Fin H) {q : SpaceTime H T} (hq : 0 < q.2) :
    ‖yCoord a q‖ ≤ ‖q.1‖ / q.2 := by
  simp only [yCoord]
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hq.le]
  exact div_le_div_of_nonneg_right ((norm_le_pi_norm q.1.1 a).trans (norm_fst_le q.1)) hq.le

/-- The function `g` grows at most linearly in the positions. -/
theorem Graph.norm_shiftFun_le (G : Graph (n + 1) m) (v : Fin n) (a : Fin H) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Fin n → Space H T, ‖G.shiftFun v a (x, t)‖ ≤ A * ‖x‖ := by
  refine ⟨∑ e, ‖G.anchoredDiff (H := H) (T := T)‖ / t e,
    Finset.sum_nonneg fun e _ => div_nonneg (norm_nonneg _) (ht e).le, fun x => ?_⟩
  rw [Graph.shiftFun, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have hinc : ‖(G.incidence e v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Graph.incidence]
    split_ifs <;> norm_num
  have hy : ‖yCoord a (G.anchoredEdgeMap e (x, t))‖
      ≤ ‖G.anchoredDiff (H := H) (T := T)‖ * ‖x‖ / t e := by
    have h1 : ‖yCoord a (G.anchoredEdgeMap e (x, t))‖ ≤ ‖G.anchoredDiff x e‖ / t e :=
      norm_yCoord_le a (q := G.anchoredEdgeMap e (x, t)) (ht e)
    refine h1.trans (div_le_div_of_nonneg_right ?_ (ht e).le)
    exact (norm_le_pi_norm (G.anchoredDiff x) e).trans
      ((G.anchoredDiff (H := H) (T := T)).le_opNorm x)
  calc ‖(G.incidence e v : ℂ) * yCoord a (G.anchoredEdgeMap e (x, t))‖
      ≤ 1 * (‖G.anchoredDiff (H := H) (T := T)‖ * ‖x‖ / t e) := by
        rw [norm_mul]
        exact mul_le_mul hinc hy (norm_nonneg _) zero_le_one
    _ = ‖G.anchoredDiff (H := H) (T := T)‖ / t e * ‖x‖ := by ring

/-- The integrand of `ω_Γ(λ, z + w δ)` times `exp(λ_v^a w)`, under a constant linear functional
`l`, as a function of the positions and of the parameter `w`. -/
noncomputable def Graph.shiftIntegrand (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) (t : Fin m → ℝ)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (p : (Fin n → Space H T) × ℂ) : ℂ :=
  ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m
    * exp (G.anchoredExponent lam z (p.1, t) + p.2 * (lam v a - G.shiftFun v a (p.1, t)))
    * l (G.anchoredForms (p.1, t))

theorem Graph.shiftIntegrand_eq (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) (t : Fin m → ℝ)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (x : Fin n → Space H T) (w : ℂ) :
    G.shiftIntegrand lam z v a t l (x, w)
      = exp (lam v a * w) * l (G.anchoredForm lam (z + w • G.shiftDir v a) (x, t)) := by
  have hexp : exp (G.anchoredExponent lam z (x, t) + w * (lam v a - G.shiftFun v a (x, t)))
      = exp (lam v a * w) * exp (-(w * G.shiftFun v a (x, t)))
        * exp (G.anchoredExponent lam z (x, t)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [G.anchoredForm_shift, G.anchoredForm_eq_smul, G.anchoredWeight_eq, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  simp only [Graph.shiftIntegrand]
  rw [hexp]
  ring

/-- For a connected graph the weight of `Graph.shiftIntegrand` has a Gaussian bound in the
positions, uniformly for `w` in a compact set. -/
theorem Graph.gaussOn_shiftWeight (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {S : Set ℂ} (hS : IsCompact S) :
    GaussOn S (fun p : (Fin n → Space H T) × ℂ => ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m
      * exp (G.anchoredExponent lam z (p.1, t)
        + p.2 * (lam v a - G.shiftFun v a (p.1, t)))) := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨δ, M, hδ, hM, hbox⟩ := exists_box (isCompact_singleton (x := t))
    (Set.singleton_subset_iff.mpr ht)
  obtain ⟨B, c, hc, hb⟩ := G.exists_weight_bound (H := H) (T := T) hG lam z hδ hM
  obtain ⟨A, hA, hg⟩ := G.norm_shiftFun_le (H := H) (T := T) v a ht
  refine ⟨B + |R| * A, c, Real.exp (|R| * ‖lam v a‖), hc, fun x w hw => ?_⟩
  have hw' : ‖w‖ ≤ |R| := (hR w hw).trans (le_abs_self R)
  have h1 : ‖((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (G.anchoredExponent lam z (x, t))‖
      ≤ Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) := by
    have h := hb (x, t) fun e => hbox t (Set.mem_singleton t) e
    rwa [G.anchoredWeight_eq lam z (x, t)] at h
  have h2 : ‖exp (w * (lam v a - G.shiftFun v a (x, t)))‖
      ≤ Real.exp (|R| * ‖lam v a‖ + |R| * A * ‖x‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    calc ‖w‖ * ‖lam v a - G.shiftFun v a (x, t)‖ ≤ |R| * (‖lam v a‖ + A * ‖x‖) :=
          mul_le_mul hw' ((norm_sub_le _ _).trans (add_le_add le_rfl (hg x))) (norm_nonneg _)
            (abs_nonneg R)
      _ = |R| * ‖lam v a‖ + |R| * A * ‖x‖ := by ring
  change ‖((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m
    * exp (G.anchoredExponent lam z (x, t) + w * (lam v a - G.shiftFun v a (x, t)))‖ ≤ _
  rw [Complex.exp_add, ← mul_assoc, norm_mul]
  calc ‖((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (G.anchoredExponent lam z (x, t))‖
        * ‖exp (w * (lam v a - G.shiftFun v a (x, t)))‖
      ≤ Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * Real.exp (|R| * ‖lam v a‖ + |R| * A * ‖x‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (|R| * ‖lam v a‖) * Real.exp ((B + |R| * A) * ‖x‖ - c * ‖x‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- For a connected graph, `Graph.shiftIntegrand` and its derivative are dominated by an
integrable function of the positions, near each value of the parameter. -/
theorem Graph.shiftIntegrand_dominated (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (w : ℂ) :
    FibreDominated volume (G.shiftIntegrand lam z v a t l) w := by
  have hu : Poly1 (Set.univ : Set ℂ) (fun p : (Fin n → Space H T) × ℂ =>
      G.anchoredExponent lam z (p.1, t) + p.2 * (lam v a - G.shiftFun v a (p.1, t))) :=
    ((G.poly1_anchoredExponent lam z).restrict ht).add
      ((Poly1.linear (ContinuousLinearMap.snd ℝ (Fin n → Space H T) ℂ)).mul
        ((Poly1.const (lam v a)).sub ((G.poly1_shiftFun v a).restrict ht)))
  have hq : Poly1 (Set.univ : Set ℂ) (fun p : (Fin n → Space H T) × ℂ =>
      l (G.anchoredForms (p.1, t))) :=
    ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply l).restrict ht
  have hW := Gauss1.const_mul_exp (((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m) hu
    fun S hS _ => G.gaussOn_shiftWeight hG lam z v a ht hS
  exact (hW.mul_poly1 hq).fibreDominated isOpen_univ (Set.mem_univ w)

/-- The derivative of `Graph.shiftIntegrand` in the parameter is its derivative along the
holomorphic coordinate `x^a` of the vertex `v`. -/
theorem Graph.shiftIntegrand_fderiv (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (x : Fin n → Space H T) (w ζ : ℂ) :
    fderiv ℝ (G.shiftIntegrand lam z v a t l) (x, w) (0, ζ)
      = ζ / 2 * (fderiv ℝ (G.shiftIntegrand lam z v a t l) (x, w)
            (Pi.single v (Pi.single a 1, 0), 0)
          + I * fderiv ℝ (G.shiftIntegrand lam z v a t l) (x, w)
            (Pi.single v (Pi.single a (-I), 0), 0)) := by
  have hu := (G.poly1_anchoredExponent (H := H) (T := T) lam z).1 x t ht
  have hg := (G.poly1_shiftFun (H := H) (T := T) v a).1 x t ht
  have hq := ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply l).1 x t ht
  have hp : ∀ e, 0 < ((x, t) : GraphSpace n m H T).2 e := ht
  have hDq : (holFrame v a).deriv (GraphDir.pos v (Sum.inlₗ a))
      (fun p : GraphSpace n m H T => l (G.anchoredForms p)) (x, t) = 0 := by
    obtain ⟨hd, h0⟩ := G.holDeriv_anchoredForms v a (GraphDir.pos v (Sum.inlₗ a)) hp
    rw [Form.deriv_linear_apply _ _ l hd, h0, map_zero]
  exact fderiv_expShift_param hu hg hq _ (lam v a) w ζ _ _
    (G.holDeriv_anchoredExponent lam z v a (GraphDir.pos v (Sum.inlₗ a)) hp)
    (G.holDeriv_shiftFun v a (GraphDir.pos v (Sum.inlₗ a)) hp) hDq

/-- **The shift along the direction of a vertex.** For a connected graph, a vertex `v` other
than the last and a holomorphic direction `a`: shifting `z_e` by `± w` in the direction `a` on
the edges which leave or enter `v` multiplies `ω_Γ(λ, z)` by `exp(-λ_v^a w)`. -/
theorem Graph.omega_shift (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) (w : ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    G.omega T lam (z + w • G.shiftDir v a) t = exp (-(lam v a * w)) • G.omega T lam z t := by
  refine Grassmann.monomial.ext_elem fun K => ?_
  set l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ := Grassmann.coeff K ∘ₗ fibreMap n m H T with hl
  have hcoeff : ∀ z' : Fin m → Fin H → ℂ, Grassmann.coeff K (G.omega T lam z' t)
      = ∫ x : Fin n → Space H T, l (G.anchoredForm lam z' (x, t)) := fun z' => by
    rw [Graph.omega, fibreIntegral_eq_fibre]
    exact Grassmann.coeff_integral volume _ K
  have hΦ : ∀ x : Fin n → Space H T, l (G.anchoredForm lam (z + w • G.shiftDir v a) (x, t))
      = exp (-(lam v a * w)) * G.shiftIntegrand lam z v a t l (x, w) := fun x => by
    rw [G.shiftIntegrand_eq, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  have h0 : ∀ x : Fin n → Space H T, l (G.anchoredForm lam z (x, t))
      = G.shiftIntegrand lam z v a t l (x, 0) := fun x => by
    rw [G.shiftIntegrand_eq]
    simp
  have hconst := integral_eq_of_fderiv_param (μ := (volume : Measure (Fin n → Space H T)))
    (fun w' => G.shiftIntegrand_dominated hG lam z v a ht l w')
    (Pi.single v (Pi.single a 1, 0)) (Pi.single v (Pi.single a (-I), 0))
    (fun x w' ζ => G.shiftIntegrand_fderiv lam z v a ht l x w' ζ) w 0
  change Grassmann.coeff K (G.omega T lam (z + w • G.shiftDir v a) t)
    = Grassmann.coeff K (exp (-(lam v a * w)) • G.omega T lam z t)
  rw [map_smul, hcoeff, hcoeff, smul_eq_mul]
  simp only [hΦ, h0]
  rw [integral_const_mul, hconst]

/-- **Statement U4(b) of `SPEC.md`**, for a vertex `v` other than the last and each holomorphic
direction `a`: the derivative of `ω_Γ(λ, z)` in `z` along the shift direction of `v`, plus
`λ_v^a ω_Γ(λ, z)`, vanishes. The statement is for each coefficient of the form, for a connected
graph, where all Schwinger times are positive. -/
theorem Graph.u4b (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (v : Fin n) (a : Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (K : Finset (Fin m)) :
    HasDerivAt (fun w : ℂ => Grassmann.coeff K (G.omega T lam (z + w • G.shiftDir v a) t))
      (-(lam v a) * Grassmann.coeff K (G.omega T lam z t)) 0 := by
  have hfun : (fun w : ℂ => Grassmann.coeff K (G.omega T lam (z + w • G.shiftDir v a) t))
      = fun w => exp (-(lam v a * w)) * Grassmann.coeff K (G.omega T lam z t) := by
    funext w
    rw [G.omega_shift T hG lam z v a w ht, map_smul, smul_eq_mul]
  rw [hfun]
  have h1 : HasDerivAt (fun w : ℂ => -(lam v a * w)) (-(lam v a)) 0 := by
    have h : HasDerivAt (fun w : ℂ => -(lam v a) * w) (-(lam v a) * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul _
    simpa only [neg_mul, mul_one] using h
  have h2 := (h1.cexp).mul_const (Grassmann.coeff K (G.omega T lam z t))
  simpa using h2

/-! ### The last vertex

The last vertex is at the origin and carries `λ = -∑_v λ_v`. Its shift direction is minus the
sum of those of the other vertices, so its statement follows from theirs. -/

/-- Shifts along the directions of several vertices. -/
theorem Graph.omega_shift_sum (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (a : Fin H) (c : Fin n → ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (s : Finset (Fin n)) :
    G.omega T lam (z + ∑ v ∈ s, c v • G.shiftDir v a) t
      = exp (-(∑ v ∈ s, lam v a * c v)) • G.omega T lam z t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.sum_insert hv, Finset.sum_insert hv, add_comm (c v • G.shiftDir v a), ← add_assoc,
      G.omega_shift T hG lam _ v a (c v) ht, ih, smul_smul, ← Complex.exp_add, neg_add]

theorem sum_castSucc_ite (u : Fin (n + 1)) :
    (∑ v : Fin n, if u = Fin.castSucc v then (1 : ℝ) else 0)
      = if u = Fin.last n then 0 else 1 := by
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · have h : ∀ v : Fin n, Fin.last n ≠ Fin.castSucc v := fun v => (Fin.castSucc_lt_last v).ne'
    simp [h]
  · have h : Fin.castSucc u' ≠ Fin.last n := (Fin.castSucc_lt_last u').ne
    simp [h, Fin.castSucc_inj]

/-- The incidence of the edge `e` at the last vertex. -/
def Graph.incidenceLast (G : Graph (n + 1) m) (e : Fin m) : ℝ :=
  (if G.src e = Fin.last n then 1 else 0) - (if G.tgt e = Fin.last n then 1 else 0)

/-- The incidences of an edge at all the vertices add up to zero. -/
theorem Graph.incidenceLast_add_sum (G : Graph (n + 1) m) (e : Fin m) :
    G.incidenceLast e + ∑ v, G.incidence e v = 0 := by
  simp only [Graph.incidence, Graph.incidenceLast, Finset.sum_sub_distrib, sum_castSucc_ite]
  split_ifs <;> simp

/-- The shift direction of the last vertex in the holomorphic direction `a`. -/
noncomputable def Graph.shiftDirLast (G : Graph (n + 1) m) (a : Fin H) : Fin m → Fin H → ℂ :=
  fun e => (G.incidenceLast e : ℂ) • (Pi.single a 1 : Fin H → ℂ)

theorem Graph.shiftDirLast_eq (G : Graph (n + 1) m) (a : Fin H) :
    G.shiftDirLast a = -∑ v, G.shiftDir v a := by
  funext e
  have h' : (G.incidenceLast e : ℂ) = -∑ v, (G.incidence e v : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (G.incidenceLast_add_sum e)
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_zero] at h
    linear_combination h
  simp only [Graph.shiftDirLast, Graph.shiftDir, Pi.neg_apply, Finset.sum_apply, h',
    ← Finset.sum_smul, neg_smul]

/-- **The shift along the direction of the last vertex**: it multiplies `ω_Γ(λ, z)` by
`exp(-λ_* w)` with `λ_* = -∑_v λ_v^a`. -/
theorem Graph.omega_shift_last (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (a : Fin H) (w : ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    G.omega T lam (z + w • G.shiftDirLast a) t
      = exp ((∑ v, lam v a) * w) • G.omega T lam z t := by
  have h : w • G.shiftDirLast a = ∑ v ∈ Finset.univ, (-w) • G.shiftDir v a := by
    rw [G.shiftDirLast_eq, smul_neg, ← Finset.smul_sum, neg_smul]
  have hexp : -(∑ v ∈ Finset.univ, lam v a * -w) = (∑ v, lam v a) * w := by
    simp [Finset.sum_mul]
  rw [h, G.omega_shift_sum T hG lam z a (fun _ => -w) ht Finset.univ, hexp]

/-- **Statement U4(b) of `SPEC.md`** for the last vertex, which carries `-∑_v λ_v`. -/
theorem Graph.u4b_last (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (a : Fin H) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) (K : Finset (Fin m)) :
    HasDerivAt (fun w : ℂ => Grassmann.coeff K (G.omega T lam (z + w • G.shiftDirLast a) t))
      ((∑ v, lam v a) * Grassmann.coeff K (G.omega T lam z t)) 0 := by
  have hfun : (fun w : ℂ => Grassmann.coeff K (G.omega T lam (z + w • G.shiftDirLast a) t))
      = fun w => exp ((∑ v, lam v a) * w) * Grassmann.coeff K (G.omega T lam z t) := by
    funext w
    rw [G.omega_shift_last T hG lam z a w ht, map_smul, smul_eq_mul]
  rw [hfun]
  have h1 : HasDerivAt (fun w : ℂ => (∑ v, lam v a) * w) ((∑ v, lam v a) * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_mul _
  have h2 := (h1.cexp).mul_const (Grassmann.coeff K (G.omega T lam z t))
  simpa using h2

end HTProof

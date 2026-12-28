module

public import HTProof.Universal.GraphHolomorphic
public import HTProof.Universal.HeatSemigroup
public import HTProof.Analysis.OneForms
public import HTProof.Universal.GraphClosedLoop

/-!
# The form of the cycle

Layer U of `SPEC.md`, for statement U6. No field appears here.

Let `H = d + 1` and `T = 0`, and let `λ` be the momenta of the vertices `0, …, d` of the cycle
`Graph.cycle d` with the edges `0 → 1 → ⋯ → H → 0`. The last vertex is the origin. Without shifts
the top coefficient of `dt_e ω(λ)` is, for every edge `e`,

  `det λ · t_e / (t_0 + ⋯ + t_H)^(H+1)`   (`Graph.omega_cycle`).

Since `ω(λ)` has degree `H`, this says that it is `det λ / (∑ t)^(H+1)` times the contraction of
`dt_0 ⋯ dt_H` with the vector field `∑_e t_e ∂/∂t_e`. Only the top coefficients are proved here.

By `Graph.omegaD_flow` the form is a Gaussian integral over the positions, times the integral over
their differentials of the ordered product of all `dy_e^a`, with the current `J_e^a` through the
edge in place of the function `y_e^a`.

* The Gaussian integral is `(π^H ∏ t / ∑ t)^H`, because the heat kernels are a semigroup
  (`Graph.sMoment_cycle`).
* One has `t_e dy_e^a = dx̄_e^a - dx̄_(e+1)^a - J_e^a dt_e`. The sum over all edges contains no
  `dx̄`, so the one-forms of the last edge can be replaced by `-∑_e J_e^a dt_e`. The product of the
  others is triangular in the `dx̄`. So the integral over the `dx̄` is `∏_a ∑_e J_e^a dt_e`, up to a
  factor (`Graph.fibre_cycle`).
* By Kirchhoff's laws the top coefficient of `dt_e ∏_a ∑_e J_e^a dt_e` is `± t_e det λ / ∑ t`
  (`Graph.coeff_flow_cycle`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graph

open MeasureTheory

open Grassmann (θ)

variable {n H T d : ℕ}

section Gauss

theorem anchorPos_eq_snoc (x : Fin n → Space H T) :
    anchorPos n H T x = (Fin.snoc x 0 : Fin (n + 1) → Space H T) := by
  funext v
  refine Fin.lastCases ?_ (fun i => ?_) v
  · rw [anchorPos_last, Fin.snoc_last]
  · rw [anchorPos_castSucc, Fin.snoc_castSucc]

/-- **The Gaussian integral of the cycle.** -/
theorem sMoment_cycle {t : Fin (d + 2) → ℝ} (ht : ∀ e, 0 < t e) :
    (cycle d).sMoment H (∅ : Finset (Fin (d + 2) × Fin 0)) t =
      (((Real.pi ^ (d + 1) * (∏ e, t e) / ∑ e, t e) ^ H : ℝ) : ℂ) := by
  have hS : 0 < ∑ e, t e := Finset.sum_pos (fun e _ => ht e) Finset.univ_nonempty
  let k (τ : ℝ) (x : Space H 0) : ℝ := (Real.pi ^ H)⁻¹ * heatRho τ x
  have hk {τ : ℝ} (hτ : 0 < τ) (x) : 0 ≤ k τ x :=
    mul_nonneg (by positivity) (heatRho_nonneg τ hτ x)
  -- the Gaussian is a product of heat kernels
  have h (x : Fin (d + 1) → Space H 0) : (cycle d).gaussFun (∅ : Finset (Fin (d + 2) × Fin 0)) t x =
      (((∏ e, (Real.pi * t e) ^ H) * ∏ e, k (t e) ((cycle d).anchoredDiff x e) : ℝ) : ℂ) := by
    have he (e) : (Real.pi * t e) ^ H * k (t e) ((cycle d).anchoredDiff x e) =
        Real.exp (-(Space.esq ((cycle d).anchoredDiff x e) / t e)) := by
      have := ht e
      simp only [k, heatRho_hol, mul_pow]
      field_simp
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun e _ => he e, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    simp [gaussFun, quad]
  have h0 : k (∑ e, t e) 0 = ((Real.pi * ∑ e, t e) ^ H)⁻¹ := by
    simp [k, heatRho_hol, Space.esq, mul_pow, mul_comm]
  have hi : ∫⁻ x : Fin (d + 1) → Space H 0, ENNReal.ofReal
      (∏ e, k (t e) ((cycle d).anchoredDiff x e)) = ENNReal.ofReal (k (∑ e, t e) 0) := by
    simp only [ENNReal.ofReal_prod_of_nonneg fun e _ => hk (ht e) _, anchoredDiff_apply,
      anchorPos_eq_snoc]
    exact lintegral_heat_loop ht
  rw [(cycle d).sMoment_eq _ ht]
  simp only [h]
  rw [integral_complex_ofReal, integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x => Finset.prod_nonneg fun e _ => hk (ht e) _), hi,
    ENNReal.toReal_ofReal (hk hS _), h0, Finset.prod_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← mul_pow]
  · congr 2
    field_simp
    ring
  · refine Measurable.aestronglyMeasurable ?_
    unfold k heatRho
    fun_prop

end Gauss

section Fibre

/-- In the cycle the edge `i`, which is not the last, starts at `i` and does not touch the vertices
before `i`. -/
theorem incidence_cycle {i v : Fin (d + 1)} (h : v ≤ i) :
    (cycle d).incidence i.castSucc v = if v = i then 1 else 0 := by
  have h1 : finRotate (d + 2) i.castSucc = i.succ := by rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have h2 : i.succ ≠ v.castSucc := (Fin.castSucc_lt_succ_iff.mpr h).ne'
  simp only [incidence, cycle, id, h1, h2, ↓reduceIte, sub_zero, Fin.castSucc_inj, eq_comm]

/-- Every vertex is the start of one edge of the cycle and the end of another. -/
theorem sum_incidence_cycle (v : Fin (d + 1)) : ∑ e, ((cycle d).incidence e v : ℂ) = 0 := by
  rw [← Complex.ofReal_sum]
  simp only [incidence, Finset.sum_sub_distrib]
  rw [Complex.ofReal_eq_zero, sub_eq_zero]
  exact (Equiv.sum_comp (finRotate (d + 2)) fun e => if e = v.castSucc then (1 : ℝ) else 0).symm

variable (J : Fin (d + 2) → Fin (d + 1) → ℂ)

theorem flowForm_pos {i v : Fin (d + 1)} (h : v ≤ i) (a b : Fin (d + 1)) :
    (cycle d).flowForm J (i.castSucc, a) (GraphDir.pos v (Sum.inlₗ b)) =
      if v = i ∧ a = b then 1 else 0 := by
  simp only [flowForm, Pi.sub_apply, Pi.smul_apply, posE_pos, timeVec_pos, incidence_cycle h]
  by_cases h1 : v = i <;> by_cases h2 : a = b <;> simp [h1, h2, Sum.inlₗ]

/-- The differentials of the positions cancel in the sum over all edges of the cycle. -/
theorem sum_flowForm (a : Fin (d + 1)) :
    ∑ e, (cycle d).flowForm J (e, a) = -∑ e, J e a • timeVec e := by
  have h := (cycle d).sum_flow_posE (H := d + 1) (T := 0) (r := 1) (fun v => by
    simpa using sum_incidence_cycle v) (Sum.inl a)
  simp only [Pi.one_apply, one_smul] at h
  simp only [flowForm, Finset.sum_sub_distrib, h, zero_sub]

/-- **The integral over the differentials of the positions** of the ordered product of the one-forms
of the cycle is the product of the one-forms `∑_e J_e^a dt_e`, up to an explicit factor. -/
theorem fibre_cycle : fibreMap (d + 1) (d + 2) (d + 1) 0 ((holSlots (d + 2) (d + 1)).map fun p =>
      ExteriorAlgebra.ι ℂ ((cycle d).flowForm J p)).prod =
    (((Real.pi ^ (-(((d + 1) * (d + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * (-1) ^ (d + 1)) •
      (List.ofFn fun a => ExteriorAlgebra.ι ℂ fun e => J e a).prod := by
  let f := (cycle d).flowForm J
  let L := holSlots (d + 1) (d + 1)
  let P := (L.map fun p => ExteriorAlgebra.ι ℂ (f (p.1.castSucc, p.2))).prod
  let u (a : Fin (d + 1)) : GraphDir (d + 1) (d + 2) (d + 1) 0 → ℂ := -∑ e, J e a • timeVec e
  let U := ((List.finRange (d + 1)).map fun a => ExteriorAlgebra.ι ℂ (u a)).prod
  -- the one-forms of the last edge are replaced modulo those of the others
  have h1 : ((holSlots (d + 2) (d + 1)).map fun p => ExteriorAlgebra.ι ℂ (f p)).prod = P * U := by
    rw [holSlots_succ, List.map_append, List.prod_append, List.map_map, List.map_map]
    refine Grassmann.mul_prod_ι_congr P _ (fun a => f (Fin.last (d + 1), a)) u fun a _ => ?_
    have h : f (Fin.last (d + 1), a) - u a = -∑ i : Fin (d + 1), f (i.castSucc, a) := by
      rw [show u a = _ from (sum_flowForm J a).symm, Fin.sum_univ_castSucc]
      abel
    rw [h, map_neg, map_sum, mul_neg, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, neg_zero]
    exact Grassmann.prod_map_ι_mul_eq_zero (i := (i, a)) L (fun p => f (p.1.castSucc, p.2))
      (mem_holSlots _)
  have h2 : Grassmann.berezin GraphDir.posList (P * U) = U := by
    rw [posList_holSlots, Grassmann.berezin_triangular]
    · rw [prod_holSlots, Finset.prod_eq_one fun p _ => ?_, one_smul]
      simp [f, flowForm_pos J le_rfl]
    · refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
      · refine List.Pairwise.map _ (fun a b hab => ?_) (List.nodup_finRange (d + 1))
        simp [f, flowForm_pos J le_rfl, hab.symm]
      · refine (List.pairwise_lt_finRange (d + 1)).imp fun {i j} hij p hp q hq => ?_
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
        simp [f, flowForm_pos J hij.le, hij.ne]
    · intro p _
      have h := Grassmann.contract_prod_ι_mul (GraphDir.pos p.1 (Sum.inlₗ p.2))
        (List.finRange (d + 1)) u (fun a _ => by simp [u, timeVec_pos]) 1 (Grassmann.contract_one _)
      rwa [mul_one] at h
  have h3 : timePart U = (-1 : ℂ) ^ (d + 1) •
      (List.ofFn fun a => ExteriorAlgebra.ι ℂ fun e => J e a).prod := by
    rw [map_list_prod, List.map_map, ← List.ofFn_eq_map, ← Grassmann.prod_ofFn_smul]
    congr 2
    funext a
    rw [← map_smul, Function.comp_apply, timePart, ExteriorAlgebra.map_apply_ι]
    congr 1
    funext e
    simp [LinearMap.funLeft_apply, u, timeVec, GraphDir.time, Pi.single_apply]
  refine (congrArg _ h1).trans ?_
  rw [fibreMap_apply, h2, h3, smul_smul]

end Fibre

section Form

/-- For the currents of the cycle the top coefficient of `dt_(e₀) ∏_a ∑_e J_e^a dt_e` is
`± t_(e₀) det λ / ∑ t`. -/
theorem coeff_flow_cycle {t : Fin (d + 2) → ℝ} (ht : ∀ e, 0 < t e)
    {B : Fin (d + 2) → Fin (d + 1) → ℂ} (hB : (cycle d).IsResponse t B)
    (lam : Fin (d + 1) → Fin (d + 1) → ℂ) (e₀ : Fin (d + 2)) :
    Grassmann.coeff Finset.univ (θ e₀ *
      (List.ofFn fun a => ExteriorAlgebra.ι ℂ fun e => edgeCurrent B lam e a).prod) *
        ((-1) ^ (d + 1) * ∑ e, (t e : ℂ)) = t e₀ * (Matrix.of lam).det := by
  let J := edgeCurrent B lam
  have hθ : θ e₀ * (List.ofFn fun a => ExteriorAlgebra.ι ℂ fun e => J e a).prod =
      (List.ofFn fun i => ExteriorAlgebra.ι ℂ
        ((Fin.cons (Pi.single e₀ 1) fun a e => J e a : Fin (d + 2) → Fin (d + 2) → ℂ) i)).prod := by
    symm
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  have hA : (Matrix.of fun (i v : Fin (d + 1)) => ((cycle d).incidence i.castSucc v : ℂ)).det =
      1 := by
    rw [Matrix.det_of_isUpperTriangular fun i v hv => ?_]
    · simp [incidence_cycle le_rfl]
    · have hv : v < i := hv
      simp [incidence_cycle hv.le, hv.ne]
  have h := det_flow (J := J) (Λ := lam) (t := fun e => (t e : ℂ)) (sum_incidence_cycle (d := d))
    (fun a v => (edgeCurrent_laws (cycle_connected d) ht hB lam a).1 v) (fun a => by
      obtain ⟨p, hp⟩ := (edgeCurrent_laws (cycle_connected d) ht hB lam a).2
      simp only [J, hp]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, sum_incidence_cycle, zero_mul, Finset.sum_const_zero]) e₀
  rw [hA, mul_one] at h
  rw [hθ, Grassmann.coeff_univ_prod_ι, h]

/-- **The form of the cycle** without shifts, in `H = d + 1` holomorphic directions. The top
coefficient of `dt_(e₀) ω(λ)` is the determinant of the momenta of all vertices but the last, times
`t_(e₀) / (∑ t)^(H+1)`. -/
theorem omega_cycle (lam : Fin (d + 1) → Fin (d + 1) → ℂ) {t : Fin (d + 2) → ℝ}
    (ht : ∀ e, 0 < t e) (e₀ : Fin (d + 2)) :
    Grassmann.coeff Finset.univ (θ e₀ * (cycle d).omega 0 lam 0 t) =
      (Matrix.of lam).det * ((t e₀ / (∑ e, t e) ^ (d + 2) : ℝ) : ℂ) := by
  obtain ⟨B, hB⟩ := (cycle d).exists_response (cycle_connected d) ht
  have hw : shiftWeight 0 Fin.elim0 (edgeCurrent B lam) = 1 := by simp [shiftWeight]
  have hc := coeff_flow_cycle ht hB lam e₀
  have hS : 0 < ∑ e, t e := Finset.sum_pos (fun e _ => ht e) Finset.univ_nonempty
  have hP : 0 < ∏ e, t e := Finset.prod_pos fun e _ => ht e
  have h1 : ((∑ e, t e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have h2 : ((∏ e, t e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have h3 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.ofReal_sum] at hc
  rw [← (cycle d).omegaD_nil 0 lam 0 Fin.elim0, omegaD_flow (cycle_connected d) lam 0 _ ht hB, hw,
    sMoment_cycle ht, fibre_cycle, smul_smul, mul_smul_comm, map_smul, smul_eq_mul,
    eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h1) hc,
    Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast, pow_mul, Finset.prod_inv_distrib,
    ← Complex.ofReal_prod]
  generalize ∏ e, t e = P at h2
  generalize ∑ e, t e = S at h1
  push_cast
  rw [div_pow, mul_pow, inv_pow]
  field_simp
  ring

end Form

end HTProof.Graph

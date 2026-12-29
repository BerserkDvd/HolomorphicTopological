module

public import HTProof.Analysis.SlowForms
public import HTProof.Universal.PropagatorAlong

/-!
# Smooth bounds for the propagator of one edge

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Fix the time `t > 0` of an
edge. Let `D x` be the relative position of its ends, a linear function of the positions `x` of the
vertices, and let `p` be a nonnegative function with `‖D x‖^2 ≤ p x` (`Energy`). Then the functions
`y` and `s` of the edge, the exponent of its propagator and the product of its one-forms are smooth,
and all their derivatives are bounded by multiples of `exp (c p x)`, for every `c > 0` (`Slow`,
`SlowForm`).

The derivatives of the Gaussian factor are bounded by its modulus times `exp (c p x)`
(`Energy.weight`). So an arbitrarily small part of a Gaussian decay in `p` controls all derivatives
of the propagator.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open scoped Classical

variable {H T : ℕ} {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [LinearOrder J] [Fintype J]
  {p : E → ℝ} {D : E →L[ℝ] Space H T} {t : ℝ}

/-- The time `t` of the edge is positive, and the nonnegative function `p` bounds the square of the
norm of the relative position `D x` of its ends. -/
structure Energy (p : E → ℝ) (D : E →L[ℝ] Space H T) (t : ℝ) : Prop where
  pos : 0 < t
  nonneg : ∀ x, 0 ≤ p x
  bound : ∀ x, ‖D x‖^2 ≤ 1 * p x

namespace Energy
variable (h : Energy p D t)
include h

/-- The complex coordinates of `D x` are smooth, and all their derivatives are bounded by multiples
of `exp (c p x)`, for every `c > 0`. -/
theorem hol (a : Fin H) : Slow p (fun x => (D x).1 a) := by
  refine Slow.linear h.nonneg ((cx a).comp ((ContinuousLinearMap.inl ℝ _ ℝ).comp D)) zero_lt_one
    fun x => le_trans ?_ (h.bound x)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (D x).1 a).trans
    (le_max_left _ ‖(D x).2‖)) _

/-- The conjugates of the complex coordinates of `D x` satisfy the bounds `Slow`. -/
theorem bar (a : Fin H) : Slow p (fun x => starRingEnd ℂ ((D x).1 a)) := by
  refine Slow.linear h.nonneg ((cxbar a).comp ((ContinuousLinearMap.inl ℝ _ ℝ).comp D)) zero_lt_one
    fun x => le_trans ?_ (h.bound x)
  change ‖starRingEnd ℂ ((D x).1 a)‖^2 ≤ _
  rw [Complex.norm_conj]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (D x).1 a).trans
    (le_max_left _ ‖(D x).2‖)) _

/-- The real coordinates of `D x` satisfy the bounds `Slow`. -/
theorem real (b : Fin T) : Slow p (fun x => ((D x).2 b : ℂ)) := by
  refine Slow.linear h.nonneg ((cr b).comp ((ContinuousLinearMap.inl ℝ _ ℝ).comp D)) zero_lt_one
    fun x => le_trans ?_ (h.bound x)
  change ‖((D x).2 b : ℂ)‖^2 ≤ _
  rw [Complex.norm_real]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (D x).2 b).trans
    (le_max_right ‖(D x).1‖ _)) _

/-- The functions `y^a` of the edge, the conjugate coordinates of `D x` divided by `t`, are smooth,
and all their derivatives are bounded by multiples of `exp (c p x)`, for every `c > 0`. -/
theorem y (a : Fin H) : Slow p (fun x => yCoord a (D x,t)) := by
  simpa only [yCoord,div_eq_mul_inv,mul_comm] using (h.bar a).const_mul (t : ℂ)⁻¹

/-- The functions `s^b` of the edge, the real coordinates of `D x` divided by `√t`, are smooth, and
all their derivatives are bounded by multiples of `exp (c p x)`, for every `c > 0`. -/
theorem z (b : Fin T) : Slow p (fun x => sCoord b (D x,t)) := by
  simpa only [sCoord,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm] using
    (h.real b).const_mul (Real.sqrt t : ℂ)⁻¹

/-- The exponent of the propagator at shift zero is smooth, and all its derivatives are bounded by
multiples of `exp (c p x)`, for every `c > 0`. -/
theorem exponent : Slow p (fun x => edgeExponent 0 (D x,t)) := by
  have hs := Slow.sum Finset.univ _ fun b _ => (h.z b).mul (h.z b)
  have hy := Slow.sum Finset.univ _ fun a _ => (h.hol a).mul (h.y a)
  simpa only [edgeExponent,Pi.zero_apply,add_zero,pow_two,neg_one_mul,sub_eq_add_neg] using
    (hs.const_mul (-1)).add (hy.const_mul (-1))

variable (F : Frame X J) (φ : X →L[ℝ] SpaceTime H T)

omit [LinearOrder J] [Fintype J] in
/-- The coefficients of the one-form `dy^a` of the edge satisfy the bounds `Slow`. -/
theorem dy (a : Fin H) :
    SlowForm p (fun x => ExteriorAlgebra.ι ℂ (F.symVec ((yD a (D x,t)).comp φ))) := by
  simp only [yD,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,Frame.symVec_add,
    Frame.symVec_smul,map_add,map_smul]
  exact SlowForm.add (SlowForm.smul (h.bar a) (SlowForm.constant h.nonneg _))
    (SlowForm.constant h.nonneg _)

omit [LinearOrder J] [Fintype J] in
/-- The coefficients of the one-form `ds^b` of the edge satisfy the bounds `Slow`. -/
theorem ds (b : Fin T) :
    SlowForm p (fun x => ExteriorAlgebra.ι ℂ (F.symVec ((sD b (D x,t)).comp φ))) := by
  simp only [sD,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,Frame.symVec_add,
    Frame.symVec_smul,map_add,map_smul]
  exact SlowForm.add (SlowForm.smul (h.real b) (SlowForm.constant h.nonneg _))
    (SlowForm.constant h.nonneg _)

/-- The coefficients of the product of the one-forms `dy^a` and `ds^b` of the edge, evaluated at the
points `P x`, are smooth, and all their derivatives are bounded by multiples of `exp (c p x)`, for
every `c > 0`. -/
theorem vectors (P : E → X) (he : ∀ x, φ (P x) = (D x,t)) :
    SlowForm p (fun x => ((vecsAlong F φ (P x)).map (ExteriorAlgebra.ι ℂ)).prod) := by
  simp only [vecsAlong,he,List.map_append,List.map_ofFn,List.prod_append,Function.comp_def]
  exact (SlowForm.ordered h.nonneg _ (h.dy F φ)).mul (SlowForm.ordered h.nonneg _ (h.ds F φ))

/-- The Gaussian factor of the propagator is smooth, and all its derivatives are bounded by
multiples of its modulus times `exp (c p x)`, for every `c > 0`. -/
theorem weight {c : ℝ} (hc : 0 < c) :
    Enveloped (fun x => ‖weightAt 0 (D x,t)‖ * Real.exp (c * p x))
      (fun x => weightAt 0 (D x,t)) := by
  let A := ((Real.pi ^ (-(T : ℝ)/2) : ℝ) : ℂ)
  have he := h.exponent.exp h.nonneg hc
  refine ⟨(he.const_mul A).1,fun k => ?_⟩
  obtain ⟨C,hC⟩ := he.2 k
  refine ⟨C,fun x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => A • (Complex.exp ∘ fun u => edgeExponent 0 (D u,t)) y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (he.contDiffAt k x),norm_smul]
  simp only [weightAt_eq_exp,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg A)).trans_eq (by
    simp only [A]
    ring)

end Energy
end HTProof.Graph.Defect
end

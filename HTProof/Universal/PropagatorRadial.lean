module

public import HTProof.Analysis.CoeffHomogeneous
public import HTProof.Analysis.ExteriorTime
public import HTProof.Universal.GraphGauss
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The coefficient of `dt` in the mixed propagator

Layer U, for statement D8 of `SPEC.md`, section 7. Let `p_t` be the coefficient of `dt` in the mixed
propagator of section 1. It is the function `π^(-T/2) t^(-H-T/2-1) e^(-|x|²/t)` times a form
`radialForm`, which does not depend on `t` (`propagatorP_radial`). The coefficients of this form are
real-linear functions of `x`. They are smooth (`radialForm_smooth`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Complex Grassmann
open scoped Classical

variable {H T : ℕ}

/-- The differentials `dx̄_a` and `dx_b`, indexed by the holomorphic and the topological
directions. -/
def radialGen : Fin H ⊕ Fin T → Dir H T
  | .inl a => Dir.bar a
  | .inr b => Dir.real b

/-- The functions `-x̄_a` and `-x_b/2` of the position. They are the coefficients of `dt/t` in
`t dy^a` and `√t ds^b`. -/
def radialLinear (x : Space H T) : Fin H ⊕ Fin T → ℂ
  | .inl a => -(starRingEnd ℂ) (x.1 a)
  | .inr b => -((x.2 b : ℝ) : ℂ) / 2

/-- The factor of `p_t` which does not depend on the time: the alternating sum over the directions
of the function `radialLinear` times the product of the differentials of the other directions. -/
def radialForm (x : Space H T) : Grassmann (Dir H T) :=
  timeCoeff (θ ∘ radialGen) (radialLinear x)
    ((List.finRange H).map Sum.inl ++ (List.finRange T).map Sum.inr)

theorem radialGen_ne (i : Fin H ⊕ Fin T) : radialGen i ≠ (Dir.time : Dir H T) := by
  cases i <;> simp [radialGen,Dir.bar,Dir.real,Dir.time]

theorem contract_radial_product (l : List (Fin H ⊕ Fin T)) :
    contract (Dir.time : Dir H T) (l.map (θ ∘ radialGen)).prod = 0 := by
  rw [← List.map_map]
  exact contract_prod_θ_of_notMem _ _ (by
    intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact radialGen_ne i he)

theorem contract_radial_coeff (c : Fin H ⊕ Fin T → ℂ) (l : List (Fin H ⊕ Fin T)) :
    contract (Dir.time : Dir H T) (timeCoeff (θ ∘ radialGen) c l) = 0 := by
  induction l with
  | nil => simp [timeCoeff]
  | cons i l ih =>
    simp only [timeCoeff,map_sub,map_smul,Function.comp_apply,contract_θ_mul]
    rw [contract_radial_product,ih,if_neg (Ne.symm (radialGen_ne i)),
      zero_smul,smul_zero,mul_zero,sub_zero,sub_zero]

/-- The coefficient of `dt` in the ordered product of the one-forms `θ_i + c_i dt` is
`timeCoeff`. -/
theorem contract_normalized (c : Fin H ⊕ Fin T → ℂ) (l : List (Fin H ⊕ Fin T)) :
    contract (Dir.time : Dir H T)
      ((l.map fun i => θ (radialGen i) + c i • θ Dir.time).prod) =
      timeCoeff (θ ∘ radialGen) c l := by
  have hv (i : Fin H ⊕ Fin T) :
      θ (Dir.time : Dir H T) * (AlgHom.id ℂ _ ((θ ∘ radialGen) i)) =
        -(AlgHom.id ℂ _ ((θ ∘ radialGen) i) * θ Dir.time) := by
    simpa only [AlgHom.id_apply,Function.comp_apply] using
      θ_mul_θ_comm (Dir.time : Dir H T) (radialGen i)
  have hs := timeCoeff_split (AlgHom.id ℂ (Grassmann (Dir H T)))
    (θ ∘ radialGen) c Dir.time hv l
  simp only [AlgHom.id_apply,Function.comp_apply] at hs
  rw [hs,map_add,contract_θ_mul,contract_radial_product,contract_radial_coeff,
      if_pos rfl,one_smul,mul_zero,sub_zero,zero_add]

/-- If the coefficients `c` are multiplied by a number `z`, the element `timeCoeff` is multiplied by
`z`. -/
theorem timeCoeff_scale (c : Fin H ⊕ Fin T → ℂ) (z : ℂ) (l : List (Fin H ⊕ Fin T)) :
    timeCoeff (θ ∘ radialGen) (fun i => z * c i) l =
      z • timeCoeff (θ ∘ radialGen) c l := by
  induction l with
  | nil => simp [timeCoeff]
  | cons i l ih =>
    simp only [timeCoeff,ih,smul_sub,smul_smul,mul_smul_comm]

/-- At a positive time the one-form `dy^a` is `1/t` times the sum of `dx̄_a` and a multiple of `dt`,
with the coefficient `radialLinear` divided by `t`. -/
theorem dy_normalized (a : Fin H) (x : Space H T) {t : ℝ} (ht : 0 < t) :
    dy a (x,t) = (t : ℂ)⁻¹ •
      (θ (radialGen (Sum.inl a : Fin H ⊕ Fin T)) +
        ((t : ℂ)⁻¹ * radialLinear x (Sum.inl a)) • θ Dir.time) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [dy,radialGen,radialLinear,smul_add,smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- At a positive time the one-form `ds^b` is `1/√t` times the sum of `dx_b` and a multiple of `dt`,
with the coefficient `radialLinear` divided by `t`. -/
theorem ds_normalized (b : Fin T) (x : Space H T) {t : ℝ} (ht : 0 < t) :
    ds b (x,t) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) •
      (θ (radialGen (Sum.inr b : Fin H ⊕ Fin T)) +
        ((t : ℂ)⁻¹ * radialLinear x (Sum.inr b)) • θ Dir.time) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  simp only [ds,radialGen,radialLinear,smul_add,smul_smul,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The Gaussian factor of the propagator is `π^(-T/2) e^(-|x|²/t)`. -/
theorem weight_radial (x : Space H T) {t : ℝ} (ht : 0 < t) :
    propagatorWeight (x,t) =
      ((Real.pi ^ (-(T : ℝ)/2) * Real.exp (-Space.esq x / t) : ℝ) : ℂ) := by
  have hs (b : Fin T) : sCoord b (x,t)^2 = ((x.2 b ^ 2 / t : ℝ) : ℂ) := by
    rw [sCoord,← Complex.ofReal_pow,div_pow,Real.sq_sqrt ht.le]
  have hy (a : Fin H) : x.1 a * yCoord a (x,t) = ((‖x.1 a‖^2 / t : ℝ) : ℂ) := by
    rw [yCoord,mul_div_assoc',Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_div]
  simp only [propagatorWeight,hs,hy,← Complex.ofReal_sum,← Complex.ofReal_neg,
    ← Complex.ofReal_sub,← Complex.ofReal_exp,← Complex.ofReal_mul]
  congr 2
  unfold Space.esq
  rw [← Finset.sum_div,← Finset.sum_div]
  ring

/-- The exponent `-H - T/2 - 1` of the time in `p_t`. -/
def radialPower (H T : ℕ) : ℝ := -(H : ℝ) - (T : ℝ)/2 - 1

/-- The power of the time as a product: a factor `1/t` for every holomorphic direction, `1/√t` for
every topological direction, and one more factor `1/t`. -/
theorem radialPower_eq (H T : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ radialPower H T = t⁻¹ ^ H * (Real.sqrt t)⁻¹ ^ T * t⁻¹ := by
  have hT : (Real.sqrt t)⁻¹ ^ T = (t ^ ((T : ℝ)/2))⁻¹ := by
    rw [inv_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 2
    ring
  unfold radialPower
  rw [Real.rpow_sub ht,Real.rpow_sub ht,Real.rpow_one,Real.rpow_neg ht.le,
    Real.rpow_natCast,hT,inv_pow]
  ring

/-- **The coefficient `p_t` of `dt` in the mixed propagator** is a function of `|x|²` and `t` times
the form `radialForm`. -/
theorem propagatorP_radial (x : Space H T) {t : ℝ} (ht : 0 < t) :
    propagatorP (x,t) =
      ((Real.pi ^ (-(T : ℝ)/2) * (t ^ radialPower H T * Real.exp (-Space.esq x / t)) : ℝ) : ℂ)
        • radialForm x := by
  simp only [propagatorP,propagator,dy_normalized _ x ht,ds_normalized _ x ht,
    Grassmann.prod_ofFn_smul,smul_mul_smul_comm,map_smul]
  -- Collect the ordered normalized factors before the time contraction.
  have hlist : ((List.ofFn fun a : Fin H => θ (radialGen (Sum.inl a : Fin H ⊕ Fin T)) +
      ((t : ℂ)⁻¹ * radialLinear x (Sum.inl a)) • θ Dir.time).prod *
      (List.ofFn fun b : Fin T => θ (radialGen (Sum.inr b : Fin H ⊕ Fin T)) +
      ((t : ℂ)⁻¹ * radialLinear x (Sum.inr b)) • θ Dir.time).prod) =
      (((List.finRange H).map Sum.inl ++ (List.finRange T).map Sum.inr).map
        fun i => θ (radialGen i) + ((t : ℂ)⁻¹ * radialLinear x i) • θ Dir.time).prod := by
    simp [List.map_append,List.prod_append,List.map_map,List.ofFn_eq_map,Function.comp_def]
  rw [hlist,contract_normalized,timeCoeff_scale,← radialForm,weight_radial x ht,
    radialPower_eq H T ht]
  simp only [smul_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  congr 1
  ring

theorem radialLinear_smooth (i : Fin H ⊕ Fin T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Space H T => radialLinear x i) := by
  cases i with
  | inl a =>
    exact (Complex.conjCLE.contDiff.comp (f := fun x : Space H T => x.1 a)
      (by fun_prop)).neg
  | inr b =>
    exact ((Complex.ofRealCLM.contDiff.comp (f := fun x : Space H T => x.2 b)
      (by fun_prop)).neg).div_const _

/-- The coefficients of the form `radialForm` are smooth. -/
theorem radialForm_smooth (I : Finset (Dir H T)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Space H T => Grassmann.coeff I (radialForm x)) := by
  have h (l : List (Fin H ⊕ Fin T)) (L : Grassmann (Dir H T) →ₗ[ℂ] ℂ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : Space H T =>
        L (timeCoeff (θ ∘ radialGen) (radialLinear x) l)) := by
    induction l generalizing L with
    | nil => simp only [timeCoeff,map_zero]; exact contDiff_const
    | cons i l ih =>
      simp only [timeCoeff,map_sub,map_smul,smul_eq_mul]
      exact ((radialLinear_smooth i).mul contDiff_const).sub
        (ih (L.comp (LinearMap.mulLeft ℂ ((θ ∘ radialGen) i))))
  exact h _ _

/-- The function `|x|²` is smooth. -/
theorem Space.esq_smooth : ContDiff ℝ (⊤ : ℕ∞) (Space.esq : Space H T → ℝ) := by
  unfold Space.esq
  simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  refine ContDiff.add (ContDiff.sum fun a _ => ?_) (ContDiff.sum fun b _ => by fun_prop)
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space H T => x.1 a) := by fun_prop
  have hr := Complex.reCLM.contDiff.comp h
  have hi := Complex.imCLM.contDiff.comp h
  exact (hr.mul hr).add (hi.mul hi)

/-- The function `|x|²` is positive for `x ≠ 0`. -/
theorem Space.esq_pos {x : Space H T} (hx : x ≠ 0) : 0 < Space.esq x :=
  (pow_pos (norm_pos_iff.mpr hx) _).trans_le (Space.norm_sq_le_esq x)

end HTProof
end

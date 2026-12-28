module

public import HTProof.Universal.GraphConverge
public import HTProof.Analysis.ProjectiveTimes

/-!
# Densities on the faces of the cube of times

Layer U, for statement U6 of `SPEC.md`. A form
of top degree in `m+1` positive times modulo scaling is given by its densities `f e` on the faces
`t_e = 1` of the cube, `e = 0, …, m`. They are the restrictions of functions of all times which are
proportional, `f e τ / τ_e = f e' τ / τ_e'`, and homogeneous of degree `-m`. `Projective f` says
this and that all `f e` are integrable over their faces. It holds for the densities of an integrable
form `ω` which is annihilated by the Euler vector field and invariant under dilations
(`Projective.of_form`). The integral of the form is the sum over the faces.

A form in `m+2` times can first be integrated over the last time, from zero to infinity. The result
is again a form in the other times modulo scaling (`Projective.last`) with the same integral
(`Projective.sum_last`). This is `projective_fubini` for the function `f e τ / τ_e`.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory

variable {m : ℕ}

theorem snoc_pos {τ : Fin m → ℝ} (hτ : ∀ e, 0 < τ e) {v : ℝ} (hv : 0 < v) :
    ∀ e, 0 < (Fin.snoc τ v : Fin (m+1) → ℝ) e :=
  Fin.lastCases (by simpa using hv) fun e => by simpa using hτ e

/-- The densities `f e` on the faces `t_e = 1` of a form in `m+1` times modulo scaling: they are
proportional, homogeneous of degree `-m`, and integrable over the faces. -/
structure Projective (f : Fin (m+1) → (Fin (m+1) → ℝ) → ℂ) : Prop where
  euler {τ} : (∀ e, 0 < τ e) → ∀ e e', f e τ * τ e' = f e' τ * τ e
  scaling {τ} : (∀ e, 0 < τ e) → ∀ {c : ℝ}, 0 < c → ∀ e, (c : ℂ) ^ m * f e (c • τ) = f e τ
  integrable (e) : IntegrableOn (fun x => f e (faceTimes e x)) (timeCube m)

namespace Projective

section Linear

variable {f g : Fin (m+1) → (Fin (m+1) → ℝ) → ℂ}

theorem add (hf : Projective f) (hg : Projective g) : Projective fun e τ => f e τ + g e τ where
  euler {τ} hτ e e' := by linear_combination hf.euler hτ e e' + hg.euler hτ e e'
  scaling {τ} hτ {c} hc e := by linear_combination hf.scaling hτ hc e + hg.scaling hτ hc e
  integrable e := (hf.integrable e).add (hg.integrable e)

theorem const_mul (hf : Projective f) (a : ℂ) : Projective fun e τ => a * f e τ where
  euler {τ} hτ e e' := by linear_combination a * hf.euler hτ e e'
  scaling {τ} hτ {c} hc e := by linear_combination a * hf.scaling hτ hc e
  integrable e := (hf.integrable e).const_mul a

/-- Only the values at positive times matter. -/
theorem congr (hf : Projective f) (h : ∀ e τ, (∀ e, 0 < τ e) → f e τ = g e τ) :
    Projective g where
  euler {τ} hτ e e' := by rw [← h _ _ hτ, ← h _ _ hτ, hf.euler hτ]
  scaling {τ} hτ {c} hc e := by
    rw [← h _ _ hτ, ← h e (c • τ) fun e => mul_pos hc (hτ e), hf.scaling hτ hc]
  integrable e := (hf.integrable e).congr_fun (fun _ hx => h _ _ (faceTimes_pos e hx))
    measurableSet_timeCube

end Linear

open Grassmann in
/-- The densities of a form `ω` in `m+1` times which is invariant under dilations. -/
theorem of_form {ω : (Fin (m+1) → ℝ) → Grassmann (Fin (m+1))}
    (he : ∀ {τ}, (∀ e, 0 < τ e) → ∀ e e',
      coeff Finset.univ (θ e * ω τ) * τ e' = coeff Finset.univ (θ e' * ω τ) * τ e)
    (hd : ∀ {τ}, (∀ e, 0 < τ e) → ∀ {c : ℝ}, 0 < c → dilate (c : ℂ) (ω (c • τ)) = ω τ)
    (hi : ∀ e, IntegrableOn (fun x => coeff Finset.univ (θ e * ω (faceTimes e x))) (timeCube m)) :
    Projective fun e τ => coeff Finset.univ (θ e * ω τ) where
  euler := he
  scaling {τ} hτ {c} hc e := by
    have h1 := congrArg (coeff (Finset.univ.erase e)) (hd hτ hc)
    rw [coeff_dilate, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel] at h1
    rw [coeff_univ_θ_mul_eq, coeff_univ_θ_mul_eq, ← h1, mul_left_comm]
  integrable := hi

variable {f : Fin (m+2) → (Fin (m+2) → ℝ) → ℂ} (hf : Projective f)
include hf

/-- All densities are multiples of one function, the density divided by the time of its face. -/
private theorem unit {τ : Fin (m+2) → ℝ} (hτ : ∀ e, 0 < τ e) (e : Fin (m+2)) :
    f e τ = f 0 τ / τ 0 * τ e := by
  rw [div_mul_eq_mul_div, hf.euler hτ 0 e,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hτ 0).ne')]

private theorem unit_smul (c : ℝ) (τ : Fin (m+2) → ℝ) (hc : 0 < c) (hτ : ∀ e, 0 < τ e) :
    f 0 (c • τ) / (c • τ) 0 = (c : ℂ) ^ (-(m+2) : ℤ) * (f 0 τ / τ 0) := by
  have h2 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h3 : (c : ℂ) ^ (-(m+2) : ℤ) = ((c : ℂ) ^ (m+1) * c)⁻¹ := by
    rw [zpow_neg, ← pow_succ]
    norm_cast
  rw [← hf.scaling hτ hc, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, h3]
  field_simp

private theorem unit_face (e : Fin (m+2)) {x : Fin (m+1) → ℝ} (hx : x ∈ timeCube (m+1)) :
    f 0 (faceTimes e x) / (faceTimes e x) 0 = f e (faceTimes e x) := by
  rw [hf.unit (faceTimes_pos e hx) e, faceTimes_same, Complex.ofReal_one, mul_one]

private theorem unit_last {τ : Fin (m+1) → ℝ} (hτ : ∀ e, 0 < τ e) (e : Fin (m+1)) :
    ∫ v in Set.Ioi (0 : ℝ), f e.castSucc (Fin.snoc τ v) = (∫ v in Set.Ioi (0 : ℝ),
      f 0 (Fin.snoc (α := fun _ => ℝ) τ v) / (Fin.snoc τ v : Fin (m+2) → ℝ) 0) * τ e := by
  rw [← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv => by
    simpa using hf.unit (snoc_pos hτ hv) e.castSucc

private theorem unit_last_face (e : Fin (m+1)) {x : Fin m → ℝ} (hx : x ∈ timeCube m) :
    ∫ v in Set.Ioi (0 : ℝ), f 0 (Fin.snoc (α := fun _ => ℝ) (faceTimes e x) v) /
      (Fin.snoc (faceTimes e x) v : Fin (m+2) → ℝ) 0 =
        ∫ v in Set.Ioi (0 : ℝ), f e.castSucc (Fin.snoc (faceTimes e x) v) := by
  rw [hf.unit_last (faceTimes_pos e hx), faceTimes_same, Complex.ofReal_one, mul_one]

private theorem unit_integrable (e : Fin (m+2)) :
    IntegrableOn (fun x => f 0 (faceTimes e x) / (faceTimes e x) 0) (timeCube (m+1)) :=
  (hf.integrable e).congr_fun (fun _ hx => (hf.unit_face e hx).symm) measurableSet_timeCube

/-- **The integral over the last time** gives a form in the other times modulo scaling. -/
theorem last : Projective fun (e : Fin (m+1)) (τ : Fin (m+1) → ℝ) =>
    ∫ v in Set.Ioi (0 : ℝ), f e.castSucc (Fin.snoc τ v) where
  euler {τ} hτ e e' := by
    rw [hf.unit_last hτ, hf.unit_last hτ]
    ring
  scaling {τ} hτ {c} hc e := by
    have h1 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h2 := projective_homogeneous (F := fun τ => f 0 τ / τ 0) hf.unit_smul c τ hc hτ
    have h3 : (c : ℂ) ^ (-(m+1) : ℤ) = ((c : ℂ) ^ m * c)⁻¹ := by
      rw [zpow_neg, ← pow_succ]
      norm_cast
    rw [hf.unit_last hτ, hf.unit_last (τ := c • τ) fun e => mul_pos hc (hτ e), h2, h3,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    field_simp
  integrable e := (projective_inner (F := fun τ => f 0 τ / τ 0) hf.unit_smul hf.unit_integrable
    e).2.congr_fun (fun _ hx => hf.unit_last_face e hx) measurableSet_timeCube

/-- **The integral over all times modulo scaling**, with the last time integrated first. -/
theorem sum_last : ∑ e, ∫ x in timeCube (m+1), f e (faceTimes e x) =
    ∑ e : Fin (m+1), ∫ x in timeCube m, ∫ v in Set.Ioi (0 : ℝ),
      f e.castSucc (Fin.snoc (faceTimes e x) v) := by
  refine (Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_timeCube
    fun x hx => ?_).trans ((projective_fubini (F := fun τ => f 0 τ / τ 0) hf.unit_smul
      hf.unit_integrable).trans (Finset.sum_congr rfl fun e _ =>
        setIntegral_congr_fun measurableSet_timeCube fun x hx => hf.unit_last_face e hx))
  exact (hf.unit_face e hx).symm

end Projective

end HTProof
end

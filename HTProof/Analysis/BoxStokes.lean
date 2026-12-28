module

public import HTProof.Analysis.Dilation
public import HTProof.Analysis.CoeffHomogeneous
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes' theorem on a box, for forms with differentiable coefficients

Layer A of `SPEC.md` (statement A3 for a box without corners at infinity): no graph and no
field appears here.

On `ℝ^(m+1)` with the coordinate frame, the flux of a form `ω` through the face `t_e = c` of a
box is the integral over the face of the coefficient of `dt_0 ⋯ dt_m` in `dt_e ω`, which is
`(-1)^e` times the coefficient of the product of the other `dt`.

* `Form.coeff_univ_d`: the top coefficient of `dω` is the divergence of the fluxes.
* `Form.integral_box_d`: the integral of the top coefficient of `dω` over a box is the sum over
  the coordinates of the flux through the upper face minus the flux through the lower face.
  This is Mathlib's divergence theorem.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

namespace Form

variable {m : ℕ}

/-- The top coefficient of `dω` is the divergence of the fluxes of `ω`. -/
theorem coeff_univ_d (ω : Form (Fin (m + 1) → ℝ) (Fin (m + 1))) (t : Fin (m + 1) → ℝ) :
    Grassmann.coeff Finset.univ (d (coordFrame (Fin (m + 1))) ω t)
      = ∑ e : Fin (m + 1), (-1 : ℂ) ^ e.val
          * fderiv ℝ (coeff (Finset.univ.erase e) ω) t (Pi.single e 1) := by
  simp only [d, dOn, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Grassmann.coeff_univ_θ_mul_eq]
  congr 1
  have h : coeff (Finset.univ.erase e)
        (mapCoeff ((coordFrame (Fin (m + 1))).deriv e) ω) t
      = (coordFrame (Fin (m + 1))).deriv e (coeff (Finset.univ.erase e) ω) t := by
    rw [mapCoeff, coeff_ofCoeff]
  refine h.trans ?_
  simp [Frame.deriv, coordFrame]

/-- **Stokes' theorem on a box.** For a form whose coefficients are differentiable on the
closed box, with the top coefficient of `dω` integrable on it, the integral of that coefficient
is the sum of the fluxes through the upper faces minus the fluxes through the lower faces. -/
theorem integral_box_d (ω : Form (Fin (m + 1) → ℝ) (Fin (m + 1))) (a b : Fin (m + 1) → ℝ)
    (hle : a ≤ b) (hdiff : ∀ t ∈ Set.Icc a b, DiffAt ω t)
    (hint : IntegrableOn
      (fun t => Grassmann.coeff Finset.univ (d (coordFrame (Fin (m + 1))) ω t))
      (Set.Icc a b) volume) :
    ∫ t in Set.Icc a b, Grassmann.coeff Finset.univ (d (coordFrame (Fin (m + 1))) ω t)
      = ∑ e : Fin (m + 1),
          ((∫ t' in Set.Icc (a ∘ e.succAbove) (b ∘ e.succAbove),
              Grassmann.coeff Finset.univ (Grassmann.θ e * ω (e.insertNth (b e) t')))
            - ∫ t' in Set.Icc (a ∘ e.succAbove) (b ∘ e.succAbove),
              Grassmann.coeff Finset.univ (Grassmann.θ e * ω (e.insertNth (a e) t'))) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℂ,
      f = fun e t => (-1 : ℂ) ^ e.val * coeff (Finset.univ.erase e) ω t := ⟨_, rfl⟩
  have hfθ : ∀ e t, Grassmann.coeff Finset.univ (Grassmann.θ e * ω t) = f e t := fun e t => by
    rw [hf, Grassmann.coeff_univ_θ_mul_eq]
    rfl
  have hfd : ∀ e, ∀ t ∈ Set.Icc a b, HasFDerivAt (f e)
      ((-1 : ℂ) ^ e.val • fderiv ℝ (coeff (Finset.univ.erase e) ω) t) t := by
    intro e t ht
    rw [hf]
    exact (hdiff t ht (Finset.univ.erase e)).hasFDerivAt.const_mul _
  have hdiv : ∀ t, ∑ e : Fin (m + 1),
        ((-1 : ℂ) ^ e.val • fderiv ℝ (coeff (Finset.univ.erase e) ω) t) (Pi.single e 1)
      = Grassmann.coeff Finset.univ (d (coordFrame (Fin (m + 1))) ω t) := by
    intro t
    rw [coeff_univ_d]
    rfl
  have hI : IntegrableOn (fun t => ∑ e : Fin (m + 1),
      ((-1 : ℂ) ^ e.val • fderiv ℝ (coeff (Finset.univ.erase e) ω) t) (Pi.single e 1))
      (Set.Icc a b) volume := by
    simp only [hdiv]
    exact hint
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hle f
    (fun e t => (-1 : ℂ) ^ e.val • fderiv ℝ (coeff (Finset.univ.erase e) ω) t) ∅
    Set.countable_empty
    (fun e t ht => (hfd e t ht).continuousAt.continuousWithinAt)
    (fun t ht e => hfd e t
      ⟨fun i => (ht.1 i (Set.mem_univ i)).1.le, fun i => (ht.1 i (Set.mem_univ i)).2.le⟩) hI
  simp only [hdiv] at h
  rw [h]
  simp only [hfθ]

end Form

end HTProof

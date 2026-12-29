module

public import HTProof.Analysis.BerezinProducts
public import HTProof.Universal.IntrinsicWickIntegral
public import HTProof.Universal.NormalPropagator
public import HTProof.Universal.SlabPropagator
public import HTProof.Universal.WickIntegral

/-!
# The propagator of the normal directions as a background

Layer U, for statement D21 of `SPEC.md`. No field appears here. The bulk is `ℂ^(h+r) × ℝ^(t+s)`, of
dimension `d`, and the defect is `ℂ^h × ℝ^t`, of dimension `p = h+t`.

Let `P_[ε,L]` be the propagator with the times between `ε` and `L`. The integral of the propagator
of the bulk over the defect is the propagator of the normal directions between the same scales, with
the sign `(-1)^(p + r t)` (`integral_slabPropagator`). For `ε → 0` and `L → ∞` the propagator of the
normal directions tends to the form `normalForm` (`tendsto_slabPropagator`), which is computed in
`NormalPropagator.lean`. As a form on the bulk it is `normalBackground`.

The sign `sourceSign` is the one with which a source on the defect makes a background in the bulk
(`Fields/SourcedAction.lean`). For an interface the background tends to `-½ sign u`
(`tendsto_normalBackground_wall`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Grassmann MeasureTheory
open scoped Real

/-! ### The propagator between two scales, integrated over the defect -/

section Slab

variable {h t r s : ℕ} {ε : ℝ} (hε : 0 < ε) (L : ℝ)

include hε

/-- **The propagator between two scales, integrated over the defect**, is the propagator of the
normal directions between these scales, up to a sign. This is `integral_source` for finite scales
and for any linear function `F` of the forms. -/
theorem integral_slabPropagator (F : Grassmann (Dir (h+r) (t+s)) →ₗ[ℂ] ℂ) (n : Space r s) :
    ((π ^ (-(h : ℝ)) : ℝ) : ℂ) * ∫ y : Space h t,
      F (berezin (tangentList h t r s) (slabPropagator ε L (joinPoint y n))) =
        (-1 : ℂ) ^ (h + t + r * t) * F (ext (normalDir h t r s) (slabPropagator ε L n)) := by
  have h1 : Set.Icc ε L ⊆ Set.Ioi 0 := fun τ hτ => hε.trans_le hτ.1
  have h2 : Integrable (fun p : Space h t × ℝ =>
      F (berezin (tangentList h t r s) (propagatorP (joinPoint p.1 n, p.2))))
        (volume.prod (volume.restrict (Set.Icc ε L))) :=
    integrable_linear F fun I => (integrable_source (h := h) (t := t) n I).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono h1 le_rfl))
  have h4 (y : Space h t) := linear_slabPropagator hε L (F ∘ₗ berezin (tangentList h t r s))
    (joinPoint y n)
  simp only [LinearMap.comp_apply] at h4
  simp only [h4]
  rw [integral_integral_swap h2, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Icc fun τ hτ => integral_defect F n (h1 hτ),
    integral_const_mul]
  exact congrArg _ (linear_slabPropagator hε L
    (F ∘ₗ (ext (normalDir h t r s)).toLinearMap) n).symm

end Slab

open Filter Topology in
/-- **All scales.** For `ε → 0` and `L → ∞` the propagator of the normal directions between the
scales `ε` and `L` tends to the form `normalForm`. -/
theorem tendsto_slabPropagator {r s : ℕ} (F : Grassmann (Dir r s) →ₗ[ℂ] ℂ) (n : Space r s) :
    Tendsto (fun p : ℝ × ℝ => F (slabPropagator p.1 p.2 n)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (F (normalForm n))) := by
  have h1 := ((aecover_Ioi_of_Ici (μ := volume) (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ))
    (tendsto_fst.mono_right nhdsWithin_le_nhds)).inter
      (aecover_Iic tendsto_snd)).integral_tendsto_of_countably_generated (integral_times n F).1
  rw [(integral_times n F).2] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  have h2 : Set.Icc p.1 p.2 ⊆ Set.Ioi 0 := fun τ hτ => hp.trans_le hτ.1
  rw [linear_slabPropagator hp, Set.Ici_inter_Iic, Measure.restrict_restrict_of_subset h2]

/-! ### The background -/

section Background

variable {H T h t r s : ℕ}

/-- A form on spacetime as a form in the differentials of the position of one vertex. The
differential of the time is mapped to zero. -/
def onVertex : Grassmann (Dir H T) →ₐ[ℂ] Grassmann (PosDir 1 H T) :=
  ExteriorAlgebra.map (LinearMap.pi fun j => LinearMap.proj (Sum.inlₗ (ofLex j).2))

/-- The coordinates of a point of the bulk normal to the defect. -/
def normalCoord (x : Space (h+r) (t+s)) : Space r s := (x.1 ∘ Fin.natAdd h, x.2 ∘ Fin.natAdd t)

/-- The coordinates of a point of the bulk along the defect. -/
def tangentCoord (x : Space (h+r) (t+s)) : Space h t := (x.1 ∘ Fin.castAdd r, x.2 ∘ Fin.castAdd s)

/-- **The propagator of the normal directions** between the scales `ε` and `L`, as a form on the
bulk, in the position of one vertex. It depends only on the coordinates normal to the defect. -/
def normalBackground (h t : ℕ) {r s : ℕ} (ε L : ℝ) : TestForm 1 (h+r) (t+s) := fun x =>
  onVertex (ext (normalDir h t r s) (slabPropagator ε L (normalCoord (x 0))))

/-- **The sign of the background which is made by a source**, `(-1)^(p (r+s-1) + r t)`. Here
`p = h+t` is the dimension of the defect, and `r+s-1` is the degree of the propagator of the normal
directions. -/
def sourceSign (h t r s : ℕ) : ℂ := (-1) ^ ((h+t) * (r+s-1) + r*t)

/-- An interface: one real normal direction. -/
theorem sourceSign_wall (h t : ℕ) : sourceSign h t 0 1 = 1 := by simp [sourceSign]

/-- One complex normal direction. -/
theorem sourceSign_pole (h t : ℕ) : sourceSign h t 1 0 = (-1) ^ t := by simp [sourceSign]

/-- One complex and one real normal direction. -/
theorem sourceSign_monopole (h t : ℕ) : sourceSign h t 1 1 = (-1) ^ h := by
  refine neg_one_pow_congr ?_
  simp only [Nat.add_sub_cancel, Nat.even_add, Nat.even_mul]
  tauto

open Filter Topology in
/-- **All scales.** For `ε → 0` and `L → ∞` the propagator of the normal directions tends to the
form `normalForm` of the normal coordinates. -/
theorem tendsto_normalBackground (F : Grassmann (PosDir 1 (h+r) (t+s)) →ₗ[ℂ] ℂ)
    (x : Fin 1 → Space (h+r) (t+s)) :
    Tendsto (fun p : ℝ × ℝ => F (normalBackground h t p.1 p.2 x)) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (F (onVertex (ext (normalDir h t r s) (normalForm (normalCoord (x 0))))))) :=
  tendsto_slabPropagator (F ∘ₗ (onVertex.comp (ext (normalDir h t r s))).toLinearMap) _

open Filter Topology in
/-- **An interface.** Let `u` be the coordinate normal to the interface. For `ε → 0` and `L → ∞`
the propagator of the normal direction, with the sign of `sourceSign`, tends to the function
`-½ sign u`. -/
theorem tendsto_normalBackground_wall (F : Grassmann (PosDir 1 (h+0) (t+1)) →ₗ[ℂ] ℂ)
    (x : Fin 1 → Space (h+0) (t+1)) :
    Tendsto (fun p : ℝ × ℝ => F (sourceSign h t 0 1 • normalBackground h t p.1 p.2 x))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (((-((SignType.sign ((x 0).2 (Fin.natAdd t 0)) : ℤ) : ℝ) / 2 : ℝ) : ℂ) * F 1)) := by
  have h1 : normalCoord (x 0) = (fun _ => 0, fun _ => (x 0).2 (Fin.natAdd t 0)) :=
    Prod.ext (funext fun a => a.elim0) (funext fun b => congrArg _ (Subsingleton.elim b 0))
  have h2 := tendsto_normalBackground F x
  rw [h1, normalForm_wall, map_smul, map_smul, map_smul, map_one, map_one] at h2
  simpa only [sourceSign_wall, one_smul, smul_eq_mul] using h2

end Background

end HTProof
end

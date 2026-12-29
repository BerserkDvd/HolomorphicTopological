module

public import HTProof.Analysis.Growth

/-!
# Restriction of the fibre to a subspace

Layer A, for statements U1 and U8(c) of `SPEC.md` with a defect (section 7). Let `f` be a function
on `X × M` with Gaussian decay along `X`, uniformly over compact subsets of `M` (`Growth.lean`), and
let `i : Y → X` be a linear map with `‖y‖ ≤ ‖i y‖`. Then `f (i y, t)` has Gaussian decay along `Y`
(`Gauss1.restrict_fibre`).
-/

@[expose] public section
noncomputable section
namespace HTProof
variable {X Y M V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup V] [NormedAddCommGroup W] {S U : Set M}
  (i : Y →L[ℝ] X) (hi : ∀ y, ‖y‖ ≤ ‖i y‖)

omit [NormedAddCommGroup M] [NormedSpace ℝ M] in
include hi in
/-- A function on `Y × M` which is bounded by a multiple of `f (i y, t)` has Gaussian decay along
`Y`. -/
theorem GaussOn.restrict_bound {f : X × M → V} (hf : GaussOn S f)
    {g : Y × M → W} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ y, ∀ t ∈ S, ‖g (y,t)‖ ≤ D * ‖f (i y,t)‖) : GaussOn S g := by
  obtain ⟨B,c,C,hc,h⟩ := hf
  refine ⟨|B| * ‖i‖,c,D*|C|,hc,fun y t ht => ?_⟩
  rw [mul_assoc D]
  refine (hb y t ht).trans (mul_le_mul_of_nonneg_left ((h _ t ht).trans ?_) hD)
  refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
  rw [mul_assoc |B|]
  exact sub_le_sub (mul_le_mul (le_abs_self _) (i.le_opNorm y) (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hi y) 2) hc.le)

include hi in
/-- The restriction of a function with Gaussian decay along the fibre to a subspace of the fibre has
the same property, together with its derivative. -/
theorem Gauss1.restrict_fibre {f : X × M → ℂ} (hf : Gauss1 U f) :
    Gauss1 U (fun z : Y × M => f (i z.1,z.2)) := by
  let j := i.prodMap (ContinuousLinearMap.id ℝ M)
  refine ⟨fun y t ht => (hf.1 (i y) t ht).comp (f := j) _ j.differentiableAt,fun S hs hp => ?_⟩
  obtain ⟨ha,hb⟩ := hf.2 S hs hp
  refine ⟨ha.restrict_bound i hi zero_le_one (fun _ _ _ => (one_mul _).ge),
    hb.restrict_bound i hi (norm_nonneg j) ?_⟩
  intro y t ht
  change ‖fderiv ℝ (f ∘ j) (y,t)‖ ≤ _
  rw [fderiv_comp (f := j) (y,t) (hf.1 (i y) t (hp ht)) j.differentiableAt,j.fderiv,mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end HTProof
end

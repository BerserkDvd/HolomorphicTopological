module

public import HTProof.Universal.Wall.FormIntegrals
public import HTProof.Universal.Wall.JumpForms

/-!
# Integrals of test forms with powers of the jump

Layer U, for statement D13 of `SPEC.md`. Let `K` be a kernel for the integrals of
`FormIntegrals.lean`, for vertices in the bulk `ℂ^h × ℝ^(t+1)`. It is `JumpRegular` if it is regular
also after multiplication with any powers `jump L u ^ k v` of the functions of the heights `u` of
the vertices `v`. For such a kernel the integrals of the forms `jumpMap L k a` and
`jumpDifferential L k a` converge absolutely for all test data `a` (`JumpRegular.jump`,
`JumpRegular.jump_d`), and they are continuous for the convergence `LocalLimit` of functions which
multiply `a` (`JumpRegular.limit`, `JumpRegular.limit_d`). For the differential this holds because
`jumpDifferential` is a finite sum of forms `jumpMap`.

At fixed times the powers of the jump do not disturb the convergence, because the jump is bounded
(`integrable_jump`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology Grassmann Graph
open Graph.Defect (cube)
open Graph.Defect.Intrinsic.WallLeaf
open scoped Classical

variable {n h t N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {L : ℝ} {p : E →L[ℝ] (Fin n → Space (h+0) (t+1))}
  {K : (Fin N → ℝ) → E → Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ} {a : TestForm n (h+0) (t+1)}

/-- The kernel `K` times powers of the jump. -/
def jumpKernel (L : ℝ) (p : E →L[ℝ] (Fin n → Space (h+0) (t+1)))
    (K : (Fin N → ℝ) → E → Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ) (k : ℕ → ℕ)
    (u : Fin N → ℝ) (z : E) : Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ :=
  (∏ v : Fin n, (jump L (height (p z v)) : ℂ) ^ k v) • K u z

omit [MeasureSpace E] in
theorem jumpKernel_apply (k : ℕ → ℕ) (u : Fin N → ℝ) (z : E) :
    jumpKernel L p K k u z (a (p z)) = K u z (jumpMap L k n a (p z)) :=
  (map_smul (K u z) _ _).symm

omit [MeasureSpace E] in
theorem jumpKernel_none {k : ℕ → ℕ} (hk : ∀ v : Fin n, k v = 0) : jumpKernel L p K k = K := by
  funext u z
  rw [jumpKernel, Finset.prod_eq_one fun v _ => by rw [hk, pow_zero], one_smul]

theorem integrates_jumpKernel {k : ℕ → ℕ} :
    Integrates L p (jumpKernel L p K k) a ↔ Integrates L p K (jumpMap L k n a) := by
  have h1 : positionIntegral p (jumpKernel L p K k) a = positionIntegral p K (jumpMap L k n a) :=
    funext fun u => integral_congr_ae (.of_forall fun z => jumpKernel_apply k u z)
  constructor <;> refine fun h2 => ⟨fun u hu => (h2.fibre u hu).congr (.of_forall fun z => ?_), ?_⟩
  exacts [jumpKernel_apply k u z, h1 ▸ h2.times, (jumpKernel_apply k u z).symm, h1 ▸ h2.times]

/-- Powers of the jump do not disturb the convergence of the integral over the positions. -/
theorem integrable_jump [BorelSpace E] (hL : 0 < L) {u : Fin N → ℝ}
    (hi : Integrable fun z => K u z (a (p z))) (k : ℕ → ℕ) :
    Integrable fun z => K u z (jumpMap L k n a (p z)) := by
  refine (hi.bdd_mul (c := 1) (f := fun z => ∏ v : Fin n, (jump L (height (p z v)) : ℂ) ^ k v) ?_
    (.of_forall fun z => ?_)).congr (.of_forall fun z => jumpKernel_apply k u z)
  · refine (Finset.measurable_fun_prod _ fun v _ => ?_).aestronglyMeasurable
    have h2 : Measurable fun z => height (p z v) :=
      (heightMap.comp ((positionOf v).comp p)).continuous.measurable
    exact (Complex.measurable_ofReal.comp ((measurable_jump L).comp h2)).pow_const _
  · rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    rw [norm_pow, Complex.norm_real]
    exact pow_le_one₀ (norm_nonneg _) ((abs_jump_le _ hL).trans (by norm_num))

/-- A kernel which is regular also with all powers of the jump. -/
def JumpRegular (L : ℝ) (p : E →L[ℝ] (Fin n → Space (h+0) (t+1)))
    (K : (Fin N → ℝ) → E → Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ) : Prop :=
  ∀ k : ℕ → ℕ, Regular L p (jumpKernel L p K k)

namespace JumpRegular
variable (hK : JumpRegular L p K) (hL : 0 < L) (k : ℕ → ℕ) (ha : IsTestData a)
include hK ha

/-- **Absolute convergence with powers of the jump.** -/
theorem jump : Integrates L p K (jumpMap L k n a) :=
  integrates_jumpKernel.mp ((hK k).integrates ha)

include hL

/-- **The integral of the differential without the jumps at the wall.** -/
theorem jump_d : Integrates L p K (jumpDifferential L k n a) ∧
    timeIntegral L p K (jumpDifferential L k n a) =
      timeIntegral L p K (jumpMap L k n (Form.d (posFrame n (h+0) (t+1)) a)) +
        ∑ w : Fin n, (k w : ℂ) *
          timeIntegral L p K (jumpMap L (lessLeaves k w) n (slopeAt L w a)) := by
  have h1 := Integrates.sum (S := Finset.univ) (fun w : Fin n => (k w : ℂ)) fun w _ =>
    hK.jump (lessLeaves k w) (slopeAt_test w hL ha)
  have h2 := (hK.jump k ha.d).add h1.1
  rw [h1.2.2] at h2
  rw [jumpDifferential_eq]
  simpa only [slopeAt_jumpMap] using h2

variable [BorelSpace E] {f : ℕ → (Fin n → Space (h+0) (t+1)) → ℂ}
  {g : (Fin n → Space (h+0) (t+1)) → ℂ} (hf : LocalLimit f g)
include hf

/-- **The integral is continuous** in functions which multiply a fixed test form with powers of the
jump. -/
theorem limit : Tendsto (fun i => timeIntegral L p K (jumpMap L k n (weightTest a (f i)))) atTop
    (𝓝 (timeIntegral L p K (jumpMap L k n (weightTest a g)))) := by
  have h1 (b : TestForm n (h+0) (t+1)) :
      timeIntegral L p (jumpKernel L p K k) b = timeIntegral L p K (jumpMap L k n b) := by
    simp only [timeIntegral, positionIntegral, jumpKernel_apply]
  simpa only [h1] using (hK k).limit hL ha hf

/-- The same for the differential. -/
theorem limit_d :
    Tendsto (fun i => timeIntegral L p K (jumpDifferential L k n (weightTest a (f i)))) atTop
      (𝓝 (timeIntegral L p K (jumpDifferential L k n (weightTest a g)))) := by
  have h1 (b : TestForm n (h+0) (t+1)) :
      timeIntegral L p (jumpKernel L p K k) b = timeIntegral L p K (jumpMap L k n b) := by
    simp only [timeIntegral, positionIntegral, jumpKernel_apply]
  have h2 (v : (Fin n → Space (h+0) (t+1)) → ℂ) (w : Fin n) :
      slopeAt L w (weightTest a v) = weightTest (slopeAt L w a) v := by
    funext x
    simp only [slopeAt, weightTest, mul_smul_comm]
    exact smul_comm _ _ _
  have h3 {v : (Fin n → Space (h+0) (t+1)) → ℂ} (hv : BoundedDerivs v) :=
    (hK.jump_d hL k (test_weight ha hv.enveloped)).2
  simp only [h3 (hf.each _), h3 hf.last, h2]
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun w _ =>
    (hK.limit hL (lessLeaves k w) (slopeAt_test w hL ha) hf).const_mul _)
  simpa only [h1] using (hK k).limit_d hL ha hf

end JumpRegular
end HTProof
end

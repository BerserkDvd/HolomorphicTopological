module

public import HTProof.Analysis.UniformPairing
public import HTProof.Universal.AmplitudeRules
public import HTProof.Universal.GraphSplitTestMoment
public import HTProof.Universal.HeatMajorant
public import HTProof.Universal.SingleVertex
public import HTProof.Universal.Wall.LocalLimit
public import HTProof.Universal.Wall.TimeCubes

/-!
# Integrals over positions and times which are linear in the test form

Layer U, for statement D13 of `SPEC.md`. The value of a graph, and each of its upper faces, is an
integral over a cube of times of an integral over positions, and it is linear in the test form `a`.
In this file it is

  `timeIntegral L p K a = ∫ u in cube N L, ∫ z, K u z (a (p z))`,

where `p z` is the configuration of the vertices and `K u z` is any linear function of the value of
the form there, the *kernel*. The inner integral is `positionIntegral`. `Integrates L p K a` says
that it converges absolutely for all times in the cube, and that the result is integrable. Then the
integral is linear in the form (`Integrates.sum`).

A kernel is `Regular` if this holds for all test data `a`, and if the integral over the positions
is bounded by a multiple of `∏ u i ^ s` with one `s > -1` for all test data. Then the integral is
continuous for the convergence `LocalLimit` of functions which multiply a fixed test form
(`Regular.limit`), and so is the integral of the differential (`Regular.limit_d`). A common bound
for a sequence comes from the bounds for single functions, by the theorem of Banach and Steinhaus
(`SmoothFamily.uniform`). So no further estimate is needed.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology Grassmann Graph
open Graph.Defect (cube measurableSet_cube cube_pos)
open scoped Classical

variable {n N H T : ℕ}

section Linear
variable {E : Type} [MeasureSpace E]

/-- The integral over the positions, for the kernel `K` and the test form `a`. -/
def positionIntegral (p : E → Fin n → Space H T)
    (K : (Fin N → ℝ) → E → Grassmann (PosDir n H T) →ₗ[ℂ] ℂ) (a : TestForm n H T)
    (u : Fin N → ℝ) : ℂ := ∫ z, K u z (a (p z))

/-- The integral over the cube of times up to `L`. -/
def timeIntegral (L : ℝ) (p : E → Fin n → Space H T)
    (K : (Fin N → ℝ) → E → Grassmann (PosDir n H T) →ₗ[ℂ] ℂ) (a : TestForm n H T) : ℂ :=
  ∫ u in cube N L, positionIntegral p K a u

/-- Absolute convergence, first in the positions and then in the times. -/
structure Integrates (L : ℝ) (p : E → Fin n → Space H T)
    (K : (Fin N → ℝ) → E → Grassmann (PosDir n H T) →ₗ[ℂ] ℂ) (a : TestForm n H T) : Prop where
  fibre : ∀ u ∈ cube N L, Integrable fun z => K u z (a (p z))
  times : IntegrableOn (positionIntegral p K a) (cube N L)

variable {L : ℝ} {p : E → Fin n → Space H T}
  {K : (Fin N → ℝ) → E → Grassmann (PosDir n H T) →ₗ[ℂ] ℂ}

/-- The convergence depends only on the form at almost all configurations. -/
theorem Integrates.congr {a b : TestForm n H T} (ha : Integrates L p K a)
    (h : ∀ᵐ z, a (p z) = b (p z)) : Integrates L p K b where
  fibre u hu := (ha.fibre u hu).congr (h.mono fun z hz => by simp only [hz])
  times := ha.times.congr (.of_forall fun u => integral_congr_ae
    (h.mono fun z hz => by simp only [hz]))

/-- **The integrals are linear**, for finite sums of forms with convergent integrals. -/
theorem Integrates.sum {ι : Type} {S : Finset ι} (c : ι → ℂ) {b : ι → TestForm n H T}
    (h : ∀ i ∈ S, Integrates L p K (b i)) : Integrates L p K (∑ i ∈ S, c i • b i) ∧
      (∀ u ∈ cube N L, positionIntegral p K (∑ i ∈ S, c i • b i) u =
        ∑ i ∈ S, c i * positionIntegral p K (b i) u) ∧
      timeIntegral L p K (∑ i ∈ S, c i • b i) = ∑ i ∈ S, c i * timeIntegral L p K (b i) := by
  have h0 (u : Fin N → ℝ) (z : E) : K u z ((∑ i ∈ S, c i • b i) (p z)) =
      ∑ i ∈ S, c i * K u z (b i (p z)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
  have h1 (u) (hu : u ∈ cube N L) : positionIntegral p K (∑ i ∈ S, c i • b i) u =
      ∑ i ∈ S, c i * positionIntegral p K (b i) u := by
    simp only [positionIntegral, h0, ← integral_const_mul]
    exact integral_finsetSum _ fun i hi => ((h i hi).fibre u hu).const_mul _
  refine ⟨⟨fun u hu => ?_, ?_⟩, h1, ?_⟩
  · simp only [h0]
    exact integrable_finsetSum _ fun i hi => ((h i hi).fibre u hu).const_mul _
  · exact IntegrableOn.congr_fun (integrable_finsetSum _ fun i hi => (h i hi).times.const_mul _)
      (fun u hu => (h1 u hu).symm) (measurableSet_cube N L)
  · rw [timeIntegral, setIntegral_congr_fun (measurableSet_cube N L) h1,
      integral_finsetSum _ fun i hi => (h i hi).times.const_mul _]
    simp only [integral_const_mul, timeIntegral]

/-- The integral of the sum of two forms, with a factor for the second one. -/
theorem Integrates.add_smul {a b : TestForm n H T} (ha : Integrates L p K a)
    (hb : Integrates L p K b) (c : ℂ) : Integrates L p K (a + c • b) ∧
      timeIntegral L p K (a + c • b) = timeIntegral L p K a + c * timeIntegral L p K b := by
  have h1 := Integrates.sum (S := Finset.univ) (fun i : Bool => if i then 1 else c)
    (b := fun i => if i then a else b) fun i _ => by cases i; exacts [hb, ha]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_smul, one_mul] at h1
  exact ⟨h1.1, h1.2.2⟩

theorem Integrates.add {a b : TestForm n H T} (ha : Integrates L p K a) (hb : Integrates L p K b) :
    Integrates L p K (a + b) ∧
      timeIntegral L p K (a + b) = timeIntegral L p K a + timeIntegral L p K b := by
  simpa only [one_smul, one_mul] using ha.add_smul hb 1

theorem positionIntegral_weight (a : TestForm n H T) (g : (Fin n → Space H T) → ℂ)
    (u : Fin N → ℝ) :
    positionIntegral p K (weightTest a g) u = ∫ z, g (p z) * K u z (a (p z)) := by
  simp only [positionIntegral, weightTest, map_smul, smul_eq_mul]

end Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] {L : ℝ}
  {p : E →L[ℝ] (Fin n → Space H T)} {K : (Fin N → ℝ) → E → Grassmann (PosDir n H T) →ₗ[ℂ] ℂ}

/-- A kernel for which the integrals of all test data converge, with an integrable bound. The map
`p` has a linear retraction. -/
structure Regular (L : ℝ) (p : E →L[ℝ] (Fin n → Space H T))
    (K : (Fin N → ℝ) → E → Grassmann (PosDir n H T) →ₗ[ℂ] ℂ) : Prop where
  integrates : ∀ {a}, IsTestData a → Integrates L p K a
  bound : ∃ s : ℝ, -1 < s ∧ ∀ {a}, IsTestData a → ∃ C : ℝ, ∀ u ∈ cube N L,
    ‖positionIntegral p K a u‖ ≤ C * ∏ i, u i ^ s
  retract : ∃ r : (Fin n → Space H T) →L[ℝ] E, ∀ z, r (p z) = z

/-- A kernel is regular if the integrals over the positions are given by functions `c * F` with the
required properties. -/
theorem Regular.of_eq {s : ℝ} (hs : -1 < s) {r : (Fin n → Space H T) →L[ℝ] E}
    (hr : ∀ z, r (p z) = z) (h : ∀ {a}, IsTestData a → ∃ (c : ℂ) (F : (Fin N → ℝ) → ℂ),
      (∀ u ∈ cube N L, (Integrable fun z => K u z (a (p z))) ∧ positionIntegral p K a u = c * F u) ∧
        IntegrableOn F (cube N L) ∧ ∃ C : ℝ, ∀ u ∈ cube N L, ‖F u‖ ≤ C * ∏ i, u i ^ s) :
    Regular L p K := by
  refine ⟨fun ha => ?_, ⟨s, hs, fun ha => ?_⟩, r, hr⟩ <;> obtain ⟨c, F, h1, h2, C, hC⟩ := h ha
  · exact ⟨fun u hu => (h1 u hu).1, IntegrableOn.congr_fun (h2.const_mul c)
      (fun u hu => (h1 u hu).2.symm) (measurableSet_cube N L)⟩
  · refine ⟨‖c‖ * C, fun u hu => ?_⟩
    rw [(h1 u hu).2, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u hu) (norm_nonneg c)

variable [BorelSpace E] {a : TestForm n H T} (hK : Regular L p K) (hL : 0 < L) (ha : IsTestData a)
  {f : ℕ → (Fin n → Space H T) → ℂ} {g : (Fin n → Space H T) → ℂ} (hf : LocalLimit f g)
include hK hL ha hf

/-- **The integral is continuous** in functions which multiply a fixed test form. -/
theorem Regular.limit : Tendsto (fun k => timeIntegral L p K (weightTest a (f k))) atTop
    (𝓝 (timeIntegral L p K (weightTest a g))) := by
  obtain ⟨s, hs, hb⟩ := hK.bound
  obtain ⟨r, hr⟩ := hK.retract
  have hF : SmoothFamily.Family fun k z => f k (p z) := (hf.comp_linear p).family
  obtain ⟨C, -, hC⟩ := SmoothFamily.uniform hF
    (fun (u : ↥(cube N L)) z => K u z (a (p z))) (fun u => (hK.integrates ha).fibre u u.2)
    (fun u => ∏ i, u.val i ^ s)
    (fun u => Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (cube_pos u.2 i) s) fun v hv => by
      obtain ⟨M, hM⟩ := hb (test_weight ha (hv.comp_linear r))
      refine ⟨M, fun u => ?_⟩
      have h1 := hM u u.2
      rw [positionIntegral_weight] at h1
      simpa only [Function.comp_apply, hr] using h1
  refine tendsto_integral_of_dominated_convergence (fun u => C * ∏ i, u i ^ s)
    (fun k => (hK.integrates (test_weight ha (hf.each k).enveloped)).times.aestronglyMeasurable)
    ((integrableOn_prod_rpow_Ioc N hs hL.le).const_mul C) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem (measurableSet_cube N L)] with u hu
    rw [positionIntegral_weight]
    exact hC ⟨u, hu⟩ k
  · filter_upwards [ae_restrict_mem (measurableSet_cube N L)] with u hu
    obtain ⟨B, -, hB⟩ := SmoothFamily.bound hF
    simp only [positionIntegral_weight]
    have h1 := (hK.integrates ha).fibre u hu
    refine tendsto_integral_of_dominated_convergence (fun z => B * ‖K u z (a (p z))‖)
      (fun k => (hF.1 k).continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (h1.norm.const_mul B) (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB k z) (norm_nonneg _)
    · exact (hf.tendsto (p z)).mul_const _

/-- The same for the differentials of the forms. -/
theorem Regular.limit_d :
    Tendsto (fun k => timeIntegral L p K (Form.d (posFrame n H T) (weightTest a (f k)))) atTop
      (𝓝 (timeIntegral L p K (Form.d (posFrame n H T) (weightTest a g)))) := by
  have h1 {v : (Fin n → Space H T) → ℂ} (hv : BoundedDerivs v) :
      timeIntegral L p K (Form.d (posFrame n H T) (weightTest a v)) =
        timeIntegral L p K (weightTest (Form.d (posFrame n H T) a) v) +
          ∑ d, timeIntegral L p K
            (weightTest (fun x => θ d * a x) ((posFrame n H T).deriv d v)) := by
    have h2 := Integrates.sum (S := Finset.univ) (fun _ : PosDir n H T => (1 : ℂ))
      fun d _ => hK.integrates (test_weight (test_leftTheta ha d)
        (hv.frameDeriv (posFrame n H T) d).enveloped)
    simp only [one_smul, one_mul] at h2
    rw [← h2.2.2, ← ((hK.integrates (test_weight ha.d hv.enveloped)).add h2.1).2]
    exact congrArg _ (dOn_weightTest (fun I => ⟨ha.1 I, ha.2.1 I⟩) hv Finset.univ)
  simp only [h1 hf.last, h1 (hf.each _)]
  exact (hK.limit hL ha.d hf).add (tendsto_finsetSum _ fun d _ =>
    hK.limit hL (test_leftTheta ha d) (hf.frameDeriv _ d))

end HTProof
end

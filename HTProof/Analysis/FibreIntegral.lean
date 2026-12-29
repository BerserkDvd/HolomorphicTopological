module

public import HTProof.Analysis.FibreDominated
public import HTProof.Analysis.GrassmannIntegral

/-!
# Fibre integration of forms commutes with the differential

Layer A of `SPEC.md`, statement A2: no graph and no field appears here.

A form on a product `X × M` is integrated along `X`: a constant linear map `L` takes its values
to the Grassmann algebra of the base `M`, and the coefficients are integrated for a measure on
`X`. The hypothesis on the form is `FibreDominated`: near a point `t₀` of the base, each
coefficient and its derivative are bounded, uniformly along `X`, by an integrable function.
The result is `Form.d_fibre`: the differential of the fibre integral at `t₀` is the fibre
integral of the differential, up to the factor by which `L` moves a differential of the base
past the differentials of the fibre.

The two analytic steps are stated for functions in `FibreDominated.lean`:
`FibreDominated.fderiv_integral_apply` is differentiation under the integral along the base, and
`FibreDominated.integral_fderiv_fibre` says that the integral of a derivative along the fibre
vanishes.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

namespace Grassmann

variable {J J' : Type*} [LinearOrder J] [Fintype J] [LinearOrder J'] [Fintype J']
  {X : Type*} [MeasurableSpace X]

/-- The coefficients of the integral are the integrals of the coefficients. -/
theorem coeff_integral (μ : Measure X) (f : X → Grassmann J) (I : Finset J) :
    coeff I (integral μ f) = ∫ x, coeff I (f x) ∂μ := by
  simp [integral, coeff, Finsupp.single_apply]

/-- A constant factor comes out of the integral. -/
theorem integral_const_smul (μ : Measure X) (c : ℂ) (f : X → Grassmann J) :
    integral μ (fun x => c • f x) = c • integral μ f := by
  simp only [integral, map_smul, smul_eq_mul, MeasureTheory.integral_const_mul, mul_smul,
    Finset.smul_sum]

/-- The integral of a finite sum of constant linear maps applied to functions with integrable
coefficients. -/
theorem integral_sum_linear (μ : Measure X) {κ : Type*} (s : Finset κ)
    (A : κ → Grassmann J →ₗ[ℂ] Grassmann J') (f : κ → X → Grassmann J)
    (hf : ∀ k ∈ s, ∀ K, Integrable (fun x => coeff K (f k x)) μ) :
    integral μ (fun x => ∑ k ∈ s, A k (f k x)) = ∑ k ∈ s, A k (integral μ (f k)) := by
  have hexp : ∀ (x : X) (I : Finset J'), coeff I (∑ k ∈ s, A k (f k x))
      = ∑ k ∈ s, ∑ K, coeff K (f k x) * coeff I (A k (monomial K)) := by
    intro x I
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hx : A k (f k x) = ∑ K, coeff K (f k x) • A k (monomial K) := by
      conv_lhs => rw [← monomial.sum_repr (f k x)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun K _ => map_smul _ _ _
    rw [hx, map_sum]
    exact Finset.sum_congr rfl fun K _ => by rw [map_smul, smul_eq_mul]
  have hint : ∀ I : Finset J', ∫ x, coeff I (∑ k ∈ s, A k (f k x)) ∂μ
      = ∑ k ∈ s, ∑ K, (∫ x, coeff K (f k x) ∂μ) * coeff I (A k (monomial K)) := by
    intro I
    simp only [hexp]
    rw [integral_finsetSum _ fun k hk =>
      integrable_finsetSum _ fun K _ => (hf k hk K).mul_const _]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun K _ => (hf k hk K).mul_const _]
    exact Finset.sum_congr rfl fun K _ => integral_mul_const _ _
  refine monomial.ext_elem fun I => ?_
  change coeff I (integral μ fun x => ∑ k ∈ s, A k (f k x))
    = coeff I (∑ k ∈ s, A k (integral μ (f k)))
  rw [coeff_integral, hint, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [integral, map_sum]

/-- A linear functional of a function with integrable coefficients is integrable. -/
theorem integrable_linear {μ : Measure X} (F : Grassmann J →ₗ[ℂ] ℂ) {v : X → Grassmann J}
    (hv : ∀ I, Integrable (fun x => coeff I (v x)) μ) : Integrable (fun x => F (v x)) μ := by
  have hx (x : X) : F (v x) = ∑ I, coeff I (v x) * F (monomial I) := by
    conv_lhs => rw [← monomial.sum_repr (v x)]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  simp_rw [hx]
  exact integrable_finsetSum _ fun I _ => (hv I).mul_const _

/-- A constant linear map commutes with the integral of a function with integrable
coefficients. -/
theorem integral_linear (μ : Measure X) (A : Grassmann J →ₗ[ℂ] Grassmann J')
    (f : X → Grassmann J) (hf : ∀ K, Integrable (fun x => coeff K (f x)) μ) :
    integral μ (fun x => A (f x)) = A (integral μ f) := by
  simpa using integral_sum_linear μ ({()} : Finset Unit) (fun _ => A) (fun _ => f)
    (fun _ _ => hf)

end Grassmann

namespace Form

section

variable {E J : Type*} [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a constant linear functional of a form. -/
theorem deriv_linear_apply (F : Frame E J) (j : J) (l : Grassmann J →ₗ[ℂ] ℂ) {ω : Form E J}
    {x : E} (hω : DiffAt ω x) :
    F.deriv j (fun y => l (ω y)) x = l (mapCoeff (F.deriv j) ω x) := by
  have hfun : (fun y => l (ω y)) = fun y => ∑ K, coeff K ω y * l (Grassmann.monomial K) := by
    funext y
    conv_lhs => rw [eq_sum_coeff ω y]
    simp [map_sum]
  rw [hfun, Frame.deriv_sum F j _ _ fun K _ => (hω K).mul_const _]
  simp only [mapCoeff, ofCoeff, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun K _ => Frame.deriv_mul_const F j (hω K) _

end

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {J JM : Type*} [LinearOrder J] [Fintype J] [LinearOrder JM] [Fintype JM]

/-- The fibre integral of a form on `X × M`: the constant linear map `L` takes the values to
the Grassmann algebra of the base, and the coefficients are integrated along `X`. -/
noncomputable def fibre (μ : Measure X) (L : Grassmann J →ₗ[ℂ] Grassmann JM)
    (ω : Form (X × M) J) : Form M JM :=
  fun t => Grassmann.integral μ fun x => L (ω (x, t))

variable [BorelSpace X] [FiniteDimensional ℝ X] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ M]

omit [FiniteDimensional ℝ X] in
/-- The fibre integral of a form with dominated coefficients has differentiable coefficients. -/
theorem diffAt_fibre {μ : Measure X} (L : Grassmann J →ₗ[ℂ] Grassmann JM)
    {ω : Form (X × M) J} {t₀ : M} (hω : ∀ K, FibreDominated μ (coeff K ω) t₀) :
    DiffAt (fibre μ L ω) t₀ := by
  intro I
  have h2 : coeff I (fibre μ L ω)
      = fun t => ∫ x, (Grassmann.coeff I ∘ₗ L) (ω (x, t)) ∂μ := by
    funext t
    exact Grassmann.coeff_integral μ _ I
  rw [h2]
  exact (FibreDominated.linear hω (Grassmann.coeff I ∘ₗ L)).hasFDerivAt_integral.differentiableAt

/-- **Fibre integration commutes with the differential** (statement A2 of `SPEC.md`).

The generators `b e` of the total space are those of the base and are differentiated along the
base; the other generators are differentiated along the fibre. The map `L` moves a generator of
the base out to the left with the factor `ε`. If the coefficients of `ω` are dominated near
`t₀`, the differential of the fibre integral at `t₀` is `ε` times the fibre integral of the
differential. -/
theorem d_fibre {μ : Measure X} [μ.IsAddHaarMeasure] (F : Frame (X × M) J) (FM : Frame M JM)
    (b : JM → J) (hb : Function.Injective b)
    (hbase : ∀ e, F.re (b e) = (0, FM.re e) ∧ F.im (b e) = (0, FM.im e))
    (hfib : ∀ j, j ∉ Set.range b → (F.re j).2 = 0 ∧ (F.im j).2 = 0)
    (L : Grassmann J →ₗ[ℂ] Grassmann JM) (ε : ℂ)
    (hL : ∀ e η, Grassmann.θ e * L η = ε • L (Grassmann.θ (b e) * η))
    {ω : Form (X × M) J} {t₀ : M} (hω : ∀ K, FibreDominated μ (coeff K ω) t₀) :
    d FM (fibre μ L ω) t₀ = ε • fibre μ L (d F ω) t₀ := by
  -- the integrals along the fibre of the derivatives of `ω`
  set V : J → Grassmann J := fun j =>
    Grassmann.integral μ fun x => mapCoeff (F.deriv j) ω (x, t₀) with hV
  have hdiff : ∀ x, DiffAt ω (x, t₀) := fun x K => by
    obtain ⟨r, g, hr, -, h⟩ := hω K
    exact (h x t₀ (Metric.mem_ball_self hr)).1
  have hcoefEq : ∀ j K, (fun x => Grassmann.coeff K (mapCoeff (F.deriv j) ω (x, t₀)))
      = fun x => F.deriv j (coeff K ω) (x, t₀) := by
    intro j K
    funext x
    exact congrFun (coeff_ofCoeff (fun I => F.deriv j (coeff I ω)) K) (x, t₀)
  have hcoef : ∀ j K,
      Integrable (fun x => Grassmann.coeff K (mapCoeff (F.deriv j) ω (x, t₀))) μ := by
    intro j K
    rw [hcoefEq]
    exact (hω K).integrable_frameDeriv F j
  -- along the fibre the integrals vanish
  have hVfib : ∀ j, j ∉ Set.range b → V j = 0 := by
    intro j hj
    refine Grassmann.monomial.ext_elem fun K => ?_
    change Grassmann.coeff K (V j) = Grassmann.coeff K 0
    rw [hV, Grassmann.coeff_integral, map_zero, hcoefEq]
    exact (hω K).integral_frameDeriv_fibre F j (hfib j hj).1 (hfib j hj).2
  -- along the base the derivative goes under the integral
  have hA : ∀ e, mapCoeff (FM.deriv e) (fibre μ L ω) t₀ = L (V (b e)) := by
    intro e
    refine Grassmann.monomial.ext_elem fun I => ?_
    change Grassmann.coeff I (mapCoeff (FM.deriv e) (fibre μ L ω) t₀)
      = Grassmann.coeff I (L (V (b e)))
    have h1 : Grassmann.coeff I (mapCoeff (FM.deriv e) (fibre μ L ω) t₀)
        = FM.deriv e (coeff I (fibre μ L ω)) t₀ :=
      congrFun (coeff_ofCoeff (fun I' => FM.deriv e (coeff I' (fibre μ L ω))) I) t₀
    have h2 : coeff I (fibre μ L ω)
        = fun t => ∫ x, (Grassmann.coeff I ∘ₗ L) (ω (x, t)) ∂μ := by
      funext t
      exact Grassmann.coeff_integral μ _ I
    have hdom : FibreDominated μ (fun p => (Grassmann.coeff I ∘ₗ L) (ω p)) t₀ :=
      FibreDominated.linear hω _
    have h3 : ∀ x, F.deriv (b e) (fun p => (Grassmann.coeff I ∘ₗ L) (ω p)) (x, t₀)
        = Grassmann.coeff I (L (mapCoeff (F.deriv (b e)) ω (x, t₀))) := fun x =>
      deriv_linear_apply F (b e) _ (hdiff x)
    rw [h1, h2, hdom.frameDeriv_integral F FM (b e) e (hbase e).1 (hbase e).2]
    simp only [h3]
    rw [← Grassmann.coeff_integral, Grassmann.integral_linear μ L _ (hcoef (b e))]
  -- the fibre integral of the differential
  have hR : fibre μ L (d F ω) t₀ = ∑ j, L (Grassmann.θ j * V j) := by
    have h := Grassmann.integral_sum_linear μ Finset.univ
      (fun j => L ∘ₗ LinearMap.mulLeft ℂ (Grassmann.θ j))
      (fun j x => mapCoeff (F.deriv j) ω (x, t₀)) (fun j _ K => hcoef j K)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
    rw [← h]
    simp only [fibre, d, dOn, map_sum]
  have hsum : ∑ j, ε • L (Grassmann.θ j * V j)
      = ∑ e, ε • L (Grassmann.θ (b e) * V (b e)) := by
    rw [← Finset.sum_image (s := Finset.univ) (g := b)
      (f := fun j => ε • L (Grassmann.θ j * V j)) hb.injOn]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have hj' : j ∉ Set.range b := fun ⟨e, he⟩ =>
      hj (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩)
    rw [hVfib j hj', mul_zero, map_zero, smul_zero]
  rw [hR, Finset.smul_sum, hsum]
  simp only [d, dOn, hA, hL]

end Form

end HTProof

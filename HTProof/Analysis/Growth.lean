module

public import HTProof.Analysis.FibreIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomial growth and Gaussian decay along the fibre

Layer A of `SPEC.md`: no graph and no field appears here.

Classes of functions on a product `X × M`, defined by bounds along `X` which are uniform over
compact subsets of an open set `U` of the base `M`:

* `Poly1 U f`: `f` and its derivative have polynomial growth;
* `Poly2 U f`: also the derivatives of `f` in fixed directions are in `Poly1 U`;
* `Gauss1 U f`: `f` and its derivative are bounded by `C exp(B ‖x‖ - c ‖x‖²)` with `c > 0`.

They are closed under the operations which build the integrands of this project: sums,
products, functions of the base alone, linear functions, and the exponential of a function of
`Poly1 U` whose modulus has a Gaussian bound. `Gauss1.fibreDominated` gives the hypothesis of
`Form.d_fibre`.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

section Growth

variable {X M : Type*} [NormedAddCommGroup X]
  {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedAddCommGroup V₁] [NormedAddCommGroup V₂]

/-- Polynomial growth along `X`, uniformly over the set `S` of the base. -/
def PolyGrowthOn (S : Set M) (f : X × M → V) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ x, ∀ t ∈ S, ‖f (x, t)‖ ≤ C * (1 + ‖x‖) ^ k

/-- A bound `C exp(B ‖x‖ - c ‖x‖²)` with `c > 0` along `X`, uniformly over the set `S` of the
base. -/
def GaussOn (S : Set M) (f : X × M → V) : Prop :=
  ∃ (B c C : ℝ), 0 < c ∧ ∀ x, ∀ t ∈ S, ‖f (x, t)‖ ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)

theorem one_add_norm_pow_le_exp (x : X) (k : ℕ) : (1 + ‖x‖) ^ k ≤ Real.exp (k * ‖x‖) := by
  calc (1 + ‖x‖) ^ k ≤ Real.exp ‖x‖ ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖x‖]) k
    _ = Real.exp (k * ‖x‖) := by rw [← Real.exp_nat_mul]

namespace PolyGrowthOn

variable {S : Set M}

/-- The bound can be taken with a nonnegative constant and any larger exponent. -/
theorem exists_bound {f : X × M → V} (h : PolyGrowthOn S f) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ k' ≥ k, ∀ x, ∀ t ∈ S, ‖f (x, t)‖ ≤ C * (1 + ‖x‖) ^ k' := by
  obtain ⟨C, k, h⟩ := h
  refine ⟨max C 0, k, le_max_right _ _, fun k' hk x t ht => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  calc ‖f (x, t)‖ ≤ C * (1 + ‖x‖) ^ k := h x t ht
    _ ≤ max C 0 * (1 + ‖x‖) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (1 + ‖x‖) ^ k' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hk) (le_max_right _ _)

theorem of_bounded {f : X × M → V} (C : ℝ) (h : ∀ x, ∀ t ∈ S, ‖f (x, t)‖ ≤ C) :
    PolyGrowthOn S f :=
  ⟨C, 0, fun x t ht => by simpa using h x t ht⟩

theorem const (c : V) : PolyGrowthOn S (fun _ : X × M => c) :=
  of_bounded ‖c‖ fun _ _ _ => le_rfl

theorem congr {f g : X × M → V} (hf : PolyGrowthOn S f)
    (h : ∀ x, ∀ t ∈ S, g (x, t) = f (x, t)) : PolyGrowthOn S g := by
  obtain ⟨C, k, hf⟩ := hf
  exact ⟨C, k, fun x t ht => by rw [h x t ht]; exact hf x t ht⟩

theorem add {f g : X × M → V} (hf : PolyGrowthOn S f) (hg : PolyGrowthOn S g) :
    PolyGrowthOn S (fun p => f p + g p) := by
  obtain ⟨C, k, hC, hf⟩ := hf.exists_bound
  obtain ⟨C', k', hC', hg⟩ := hg.exists_bound
  refine ⟨C + C', max k k', fun x t ht => ?_⟩
  calc ‖f (x, t) + g (x, t)‖ ≤ ‖f (x, t)‖ + ‖g (x, t)‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ max k k' + C' * (1 + ‖x‖) ^ max k k' :=
        add_le_add (hf _ (le_max_left _ _) x t ht) (hg _ (le_max_right _ _) x t ht)
    _ = (C + C') * (1 + ‖x‖) ^ max k k' := by ring

/-- A function whose norm is at most the product of the norms of two functions of polynomial
growth has polynomial growth. -/
theorem of_norm_le_mul {f : X × M → V₁} {g : X × M → V₂} {h : X × M → V}
    (hf : PolyGrowthOn S f) (hg : PolyGrowthOn S g)
    (hh : ∀ x, ∀ t ∈ S, ‖h (x, t)‖ ≤ ‖f (x, t)‖ * ‖g (x, t)‖) : PolyGrowthOn S h := by
  obtain ⟨C, k, hC, hf⟩ := hf.exists_bound
  obtain ⟨C', k', hC', hg⟩ := hg.exists_bound
  refine ⟨C * C', k + k', fun x t ht => ?_⟩
  calc ‖h (x, t)‖ ≤ ‖f (x, t)‖ * ‖g (x, t)‖ := hh x t ht
    _ ≤ (C * (1 + ‖x‖) ^ k) * (C' * (1 + ‖x‖) ^ k') :=
        mul_le_mul (hf k le_rfl x t ht) (hg k' le_rfl x t ht) (norm_nonneg _)
          (mul_nonneg hC (by positivity))
    _ = C * C' * (1 + ‖x‖) ^ (k + k') := by ring

theorem mul {f g : X × M → ℂ} (hf : PolyGrowthOn S f) (hg : PolyGrowthOn S g) :
    PolyGrowthOn S (fun p => f p * g p) :=
  of_norm_le_mul hf hg fun _ _ _ => (norm_mul _ _).le

end PolyGrowthOn

namespace GaussOn

variable {S : Set M}

theorem congr {f g : X × M → V} (hf : GaussOn S f)
    (h : ∀ x, ∀ t ∈ S, g (x, t) = f (x, t)) : GaussOn S g := by
  obtain ⟨B, c, C, hc, hf⟩ := hf
  exact ⟨B, c, C, hc, fun x t ht => by rw [h x t ht]; exact hf x t ht⟩

theorem add {f g : X × M → V} (hf : GaussOn S f) (hg : GaussOn S g) :
    GaussOn S (fun p => f p + g p) := by
  obtain ⟨B, c, C, hc, hf⟩ := hf
  obtain ⟨B', c', C', hc', hg⟩ := hg
  refine ⟨max B B', min c c', max C 0 + max C' 0, lt_min hc hc', fun x t ht => ?_⟩
  have hsq : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
  have h1 : Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)
      ≤ Real.exp (max B B' * ‖x‖ - min c c' * ‖x‖ ^ 2) :=
    Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq))
  have h2 : Real.exp (B' * ‖x‖ - c' * ‖x‖ ^ 2)
      ≤ Real.exp (max B B' * ‖x‖ - min c c' * ‖x‖ ^ 2) :=
    Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hsq))
  calc ‖f (x, t) + g (x, t)‖ ≤ ‖f (x, t)‖ + ‖g (x, t)‖ := norm_add_le _ _
    _ ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) + C' * Real.exp (B' * ‖x‖ - c' * ‖x‖ ^ 2) :=
        add_le_add (hf x t ht) (hg x t ht)
    _ ≤ max C 0 * Real.exp (max B B' * ‖x‖ - min c c' * ‖x‖ ^ 2)
          + max C' 0 * Real.exp (max B B' * ‖x‖ - min c c' * ‖x‖ ^ 2) :=
        add_le_add
          (mul_le_mul (le_max_left _ _) h1 (Real.exp_pos _).le (le_max_right _ _))
          (mul_le_mul (le_max_left _ _) h2 (Real.exp_pos _).le (le_max_right _ _))
    _ = (max C 0 + max C' 0) * Real.exp (max B B' * ‖x‖ - min c c' * ‖x‖ ^ 2) := by ring

/-- A function whose norm is at most the product of the norms of a function with a Gaussian
bound and a function of polynomial growth has a Gaussian bound. -/
theorem of_norm_le_mul {f : X × M → V₁} {g : X × M → V₂} {h : X × M → V}
    (hf : GaussOn S f) (hg : PolyGrowthOn S g)
    (hh : ∀ x, ∀ t ∈ S, ‖h (x, t)‖ ≤ ‖f (x, t)‖ * ‖g (x, t)‖) : GaussOn S h := by
  obtain ⟨B, c, C, hc, hf⟩ := hf
  obtain ⟨C', k, hC', hg⟩ := hg.exists_bound
  refine ⟨B + k, c, max C 0 * C', hc, fun x t ht => ?_⟩
  calc ‖h (x, t)‖ ≤ ‖f (x, t)‖ * ‖g (x, t)‖ := hh x t ht
    _ ≤ (max C 0 * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) * (C' * Real.exp (k * ‖x‖)) :=
        mul_le_mul
          ((hf x t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
          ((hg k le_rfl x t ht).trans
            (mul_le_mul_of_nonneg_left (one_add_norm_pow_le_exp x k) hC'))
          (norm_nonneg _) (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    _ = max C 0 * C' * Real.exp ((B + k) * ‖x‖ - c * ‖x‖ ^ 2) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring

end GaussOn

end Growth

section Integrable

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The function `exp(B ‖x‖ - c ‖x‖²)` with `c > 0` is integrable on a finite-dimensional
space. -/
theorem integrable_exp_norm (μ : Measure X) [μ.IsAddHaarMeasure] (B : ℝ) {c : ℝ}
    (hc : 0 < c) : Integrable (fun x : X => Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) μ := by
  set N : ℕ := Module.finrank ℝ X + 1 with hN
  have hlt : (Module.finrank ℝ X : ℝ) < (N : ℝ) := by
    rw [hN]
    push_cast
    linarith
  have hbase := (integrable_one_add_norm (E := X) (μ := μ) hlt).const_mul
    (Real.exp ((B + N) ^ 2 / (4 * c)))
  refine hbase.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  have hs : 0 ≤ ‖x‖ := norm_nonneg x
  have hquad : (B + N) * ‖x‖ - c * ‖x‖ ^ 2 ≤ (B + N) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * ‖x‖ - (B + N))]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * (1 + ‖x‖) ^ N
      ≤ Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) * Real.exp (N * ‖x‖) :=
        mul_le_mul_of_nonneg_left (one_add_norm_pow_le_exp x N) (Real.exp_pos _).le
    _ = Real.exp ((B + N) * ‖x‖ - c * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp ((B + N) ^ 2 / (4 * c)) := Real.exp_le_exp.mpr hquad

end Integrable

section Classes

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup M]
  [NormedSpace ℝ M]

/-- The function is differentiable over `U`, and over each compact subset of `U` the function
and its derivative have polynomial growth along `X`. -/
def Poly1 (U : Set M) (f : X × M → ℂ) : Prop :=
  (∀ x, ∀ t ∈ U, DifferentiableAt ℝ f (x, t)) ∧
    ∀ S, IsCompact S → S ⊆ U → PolyGrowthOn S f ∧ PolyGrowthOn S (fderiv ℝ f)

/-- The function is in `Poly1 U`, and so are its derivatives in fixed directions. -/
def Poly2 (U : Set M) (f : X × M → ℂ) : Prop :=
  Poly1 U f ∧ ∀ v, Poly1 U (fun p => fderiv ℝ f p v)

/-- The function is differentiable over `U`, and over each compact subset of `U` the function
and its derivative have a Gaussian bound along `X`. -/
def Gauss1 (U : Set M) (f : X × M → ℂ) : Prop :=
  (∀ x, ∀ t ∈ U, DifferentiableAt ℝ f (x, t)) ∧
    ∀ S, IsCompact S → S ⊆ U → GaussOn S f ∧ GaussOn S (fderiv ℝ f)

/-- A function which is differentiable at the points of a fibre is continuous along it. -/
theorem continuous_fibre_of_differentiableAt {f : X × M → ℂ} {t₀ : M}
    (h : ∀ x, DifferentiableAt ℝ f (x, t₀)) : Continuous fun x => f (x, t₀) :=
  continuous_iff_continuousAt.2 fun x =>
    ((h x).continuousAt).comp (f := fun x' : X => (x', t₀))
      (continuous_id.prodMk continuous_const).continuousAt

theorem norm_comp_snd_le (A : M →L[ℝ] ℂ) :
    ‖A.comp (ContinuousLinearMap.snd ℝ X M)‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p =>
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))

namespace Poly1

variable {U : Set M} {f g : X × M → ℂ}

theorem const (c : ℂ) : Poly1 U (fun _ : X × M => c) :=
  ⟨fun _ _ _ => differentiableAt_const _, fun _ _ _ =>
    ⟨PolyGrowthOn.const c, PolyGrowthOn.of_bounded 0 fun x t _ => by simp⟩⟩

theorem add (hf : Poly1 U f) (hg : Poly1 U g) : Poly1 U (fun p => f p + g p) :=
  ⟨fun x t ht => (hf.1 x t ht).fun_add (hg.1 x t ht), fun S hS hSU =>
    ⟨(hf.2 S hS hSU).1.add (hg.2 S hS hSU).1,
      ((hf.2 S hS hSU).2.add (hg.2 S hS hSU).2).congr fun x t ht =>
        fderiv_fun_add (hf.1 x t (hSU ht)) (hg.1 x t (hSU ht))⟩⟩

theorem mul (hf : Poly1 U f) (hg : Poly1 U g) : Poly1 U (fun p => f p * g p) := by
  refine ⟨fun x t ht => (hf.1 x t ht).fun_mul (hg.1 x t ht), fun S hS hSU =>
    ⟨(hf.2 S hS hSU).1.mul (hg.2 S hS hSU).1, ?_⟩⟩
  have h1 : PolyGrowthOn S (fun p => f p • fderiv ℝ g p) :=
    PolyGrowthOn.of_norm_le_mul (hf.2 S hS hSU).1 (hg.2 S hS hSU).2
      fun x t _ => (norm_smul _ _).le
  have h2 : PolyGrowthOn S (fun p => g p • fderiv ℝ f p) :=
    PolyGrowthOn.of_norm_le_mul (hg.2 S hS hSU).1 (hf.2 S hS hSU).2
      fun x t _ => (norm_smul _ _).le
  exact (h1.add h2).congr fun x t ht =>
    fderiv_fun_mul (hf.1 x t (hSU ht)) (hg.1 x t (hSU ht))

theorem const_mul (hf : Poly1 U f) (c : ℂ) : Poly1 U (fun p => c * f p) :=
  (const c).mul hf

theorem neg (hf : Poly1 U f) : Poly1 U (fun p => -f p) := by
  simpa using hf.const_mul (-1)

theorem sub (hf : Poly1 U f) (hg : Poly1 U g) : Poly1 U (fun p => f p - g p) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {κ : Type*} (s : Finset κ) (F : κ → X × M → ℂ) (h : ∀ k ∈ s, Poly1 U (F k)) :
    Poly1 U (fun p => ∑ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const 0 : Poly1 U (fun _ : X × M => (0 : ℂ)))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

theorem finset_prod {κ : Type*} (s : Finset κ) (F : κ → X × M → ℂ)
    (h : ∀ k ∈ s, Poly1 U (F k)) : Poly1 U (fun p => ∏ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const 1 : Poly1 U (fun _ : X × M => (1 : ℂ)))
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

/-- Two functions which agree over the open set `U` are in `Poly1 U` together. -/
theorem congr (hU : IsOpen U) (hf : Poly1 U f) (h : ∀ x, ∀ t ∈ U, g (x, t) = f (x, t)) :
    Poly1 U g := by
  have hev : ∀ x, ∀ t ∈ U, g =ᶠ[nhds (x, t)] f := fun x t ht => by
    have hopen : IsOpen {p : X × M | p.2 ∈ U} := hU.preimage continuous_snd
    filter_upwards [hopen.mem_nhds (show (x, t) ∈ {p : X × M | p.2 ∈ U} from ht)] with p hp
    exact h p.1 p.2 hp
  exact ⟨fun x t ht => ((hev x t ht).differentiableAt_iff).mpr (hf.1 x t ht), fun S hS hSU =>
    ⟨(hf.2 S hS hSU).1.congr fun x t ht => h x t (hSU ht),
      (hf.2 S hS hSU).2.congr fun x t ht => (hev x t (hSU ht)).fderiv_eq⟩⟩

/-- A continuous linear function is in `Poly1 U`. -/
theorem linear (l : X × M →L[ℝ] ℂ) : Poly1 U (fun p => l p) := by
  refine ⟨fun x t _ => l.differentiableAt, fun S hS _ =>
    ⟨?_, PolyGrowthOn.of_bounded ‖l‖ fun x t _ => by rw [l.fderiv]⟩⟩
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  refine ⟨‖l‖ * (1 + |R|), 1, fun x t ht => ?_⟩
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hR' : ‖t‖ ≤ |R| := (hR t ht).trans (le_abs_self R)
  have hR0 : 0 ≤ |R| := abs_nonneg R
  calc ‖l (x, t)‖ ≤ ‖l‖ * ‖(x, t)‖ := l.le_opNorm _
    _ ≤ ‖l‖ * ((1 + |R|) * (1 + ‖x‖) ^ 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [pow_one, Prod.norm_def]
        refine max_le ?_ ?_ <;> nlinarith
    _ = ‖l‖ * (1 + |R|) * (1 + ‖x‖) ^ 1 := by ring

/-- A continuously differentiable function of the base alone is in `Poly1 U`. -/
theorem of_base (hU : IsOpen U) {g : M → ℂ} (hg : ContDiffOn ℝ 1 g U) :
    Poly1 U (fun p : X × M => g p.2) := by
  have hd : ∀ t ∈ U, DifferentiableAt ℝ g t := fun t ht =>
    (hg.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  have hfd : ∀ x, ∀ t ∈ U, fderiv ℝ (fun p : X × M => g p.2) (x, t)
      = (fderiv ℝ g t).comp (ContinuousLinearMap.snd ℝ X M) := fun x t ht =>
    ((hd t ht).hasFDerivAt.comp (x, t) hasFDerivAt_snd).fderiv
  refine ⟨fun x t ht => (hd t ht).comp (x, t) differentiableAt_snd, fun S hS hSU => ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hg.continuousOn.mono hSU)
    exact PolyGrowthOn.of_bounded C fun x t ht => hC t ht
  · obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
      ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hSU)
    refine PolyGrowthOn.of_bounded C fun x t ht => ?_
    rw [hfd x t (hSU ht)]
    exact (norm_comp_snd_le _).trans (hC t ht)

/-- A differentiable function of the fibre alone which is bounded, with bounded derivative, is
in `Poly1 U`. -/
theorem of_fibre {g : X → ℂ} (hd : Differentiable ℝ g) {C C' : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (hC' : ∀ x, ‖fderiv ℝ g x‖ ≤ C') : Poly1 U (fun p : X × M => g p.1) := by
  have hfd : ∀ p : X × M, fderiv ℝ (fun p : X × M => g p.1) p
      = (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ X M) := fun p =>
    ((hd p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv
  refine ⟨fun x t _ => (hd x).comp (x, t) differentiableAt_fst, fun S _ _ =>
    ⟨PolyGrowthOn.of_bounded C fun x t _ => hC x, PolyGrowthOn.of_bounded C' fun x t _ => ?_⟩⟩
  rw [hfd]
  refine (ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC' x)) fun p => ?_)
  exact ((fderiv ℝ g x).le_opNorm _).trans
    (mul_le_mul (hC' x) (norm_fst_le p) (norm_nonneg _) ((norm_nonneg _).trans (hC' x)))

/-- The restriction of a function of `Poly1 U` to the fibre over a point of `U`, as a function
on the product with another base on which it does not depend. -/
theorem restrict {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (hf : Poly1 U f)
    {t₀ : M} (ht₀ : t₀ ∈ U) :
    Poly1 (Set.univ : Set N) (fun p : X × N => f (p.1, t₀)) := by
  have hA : ∀ p : X × N, HasFDerivAt (fun p : X × N => ((p.1, t₀) : X × M))
      ((ContinuousLinearMap.fst ℝ X N).prod (0 : X × N →L[ℝ] M)) p := fun p =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_const t₀ p)
  have hd : ∀ p : X × N, HasFDerivAt (fun p : X × N => f (p.1, t₀))
      ((fderiv ℝ f (p.1, t₀)).comp
        ((ContinuousLinearMap.fst ℝ X N).prod (0 : X × N →L[ℝ] M))) p := fun p =>
    ((hf.1 p.1 t₀ ht₀).hasFDerivAt).comp p (hA p)
  have hnorm : ‖(ContinuousLinearMap.fst ℝ X N).prod (0 : X × N →L[ℝ] M)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]
      exact max_le (norm_fst_le p) (by simp)
  obtain ⟨h1, h2⟩ := hf.2 {t₀} isCompact_singleton (Set.singleton_subset_iff.mpr ht₀)
  refine ⟨fun x w _ => (hd (x, w)).differentiableAt, fun S _ _ => ⟨?_, ?_⟩⟩
  · obtain ⟨C, k, h⟩ := h1
    exact ⟨C, k, fun x w _ => h x t₀ rfl⟩
  · obtain ⟨C, k, hC, h⟩ := h2.exists_bound
    refine ⟨C, k, fun x w _ => ?_⟩
    rw [(hd (x, w)).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ f (x, t₀)‖ * ‖(ContinuousLinearMap.fst ℝ X N).prod (0 : X × N →L[ℝ] M)‖
        ≤ (C * (1 + ‖x‖) ^ k) * 1 :=
          mul_le_mul (h k le_rfl x t₀ rfl) hnorm (norm_nonneg _)
            (mul_nonneg hC (by positivity))
      _ = C * (1 + ‖x‖) ^ k := mul_one _

end Poly1

namespace Poly2

variable {U : Set M} {f g : X × M → ℂ}

theorem poly1 (hf : Poly2 U f) : Poly1 U f := hf.1

theorem const (c : ℂ) : Poly2 U (fun _ : X × M => c) :=
  ⟨Poly1.const c, fun v => by simpa using (Poly1.const 0 : Poly1 U (fun _ : X × M => (0 : ℂ)))⟩

theorem add (hU : IsOpen U) (hf : Poly2 U f) (hg : Poly2 U g) :
    Poly2 U (fun p => f p + g p) :=
  ⟨hf.1.add hg.1, fun v => ((hf.2 v).add (hg.2 v)).congr hU fun x t ht => by
    rw [fderiv_fun_add (hf.1.1 x t ht) (hg.1.1 x t ht)]
    rfl⟩

theorem mul (hU : IsOpen U) (hf : Poly2 U f) (hg : Poly2 U g) :
    Poly2 U (fun p => f p * g p) :=
  ⟨hf.1.mul hg.1, fun v => ((hf.1.mul (hg.2 v)).add (hg.1.mul (hf.2 v))).congr hU
    fun x t ht => by
      rw [fderiv_fun_mul (hf.1.1 x t ht) (hg.1.1 x t ht)]
      rfl⟩

theorem linear (l : X × M →L[ℝ] ℂ) : Poly2 U (fun p => l p) :=
  ⟨Poly1.linear l, fun v => by simpa using (Poly1.const (l v) : Poly1 U (fun _ : X × M => l v))⟩

/-- A twice continuously differentiable function of the base alone is in `Poly2 U`. -/
theorem of_base (hU : IsOpen U) {g : M → ℂ} (hg : ContDiffOn ℝ 2 g U) :
    Poly2 U (fun p : X × M => g p.2) := by
  refine ⟨Poly1.of_base hU (hg.of_le one_le_two), fun v => ?_⟩
  have h1 : ContDiffOn ℝ 1 (fun t => fderiv ℝ g t v.2) U :=
    (hg.fderiv_of_isOpen hU (by rw [one_add_one_eq_two])).clm_apply contDiffOn_const
  refine (Poly1.of_base (X := X) hU h1).congr hU fun x t ht => ?_
  have hd : DifferentiableAt ℝ g t :=
    (hg.contDiffAt (hU.mem_nhds ht)).differentiableAt two_ne_zero
  have hfd : fderiv ℝ (fun p : X × M => g p.2) (x, t)
      = (fderiv ℝ g t).comp (ContinuousLinearMap.snd ℝ X M) :=
    (hd.hasFDerivAt.comp (x, t) hasFDerivAt_snd).fderiv
  rw [hfd]
  rfl

/-- The derivative along a direction of a frame of a function of `Poly2 U` is in `Poly1 U`. -/
theorem frameDeriv {J : Type*} (hf : Poly2 U f) (F : Frame (X × M) J) (j : J) :
    Poly1 U (F.deriv j f) :=
  (hf.2 (F.re j)).add ((hf.2 (F.im j)).const_mul Complex.I)

end Poly2

namespace Gauss1

variable {U : Set M}

/-- A constant times the exponential of a function of `Poly1 U` is in `Gauss1 U`, if it has a
Gaussian bound over each compact subset of `U`. -/
theorem const_mul_exp (κ : ℂ) {u : X × M → ℂ} (hu : Poly1 U u)
    (hW : ∀ S, IsCompact S → S ⊆ U → GaussOn S (fun p => κ * Complex.exp (u p))) :
    Gauss1 U (fun p => κ * Complex.exp (u p)) := by
  have hd : ∀ x, ∀ t ∈ U, HasFDerivAt (fun p => κ * Complex.exp (u p))
      ((κ * Complex.exp (u (x, t))) • fderiv ℝ u (x, t)) (x, t) := fun x t ht => by
    have h := ((hu.1 x t ht).hasFDerivAt.cexp).const_mul κ
    rwa [smul_smul] at h
  refine ⟨fun x t ht => (hd x t ht).differentiableAt, fun S hS hSU => ⟨hW S hS hSU, ?_⟩⟩
  refine GaussOn.of_norm_le_mul (hW S hS hSU) (hu.2 S hS hSU).2 fun x t ht => ?_
  rw [(hd x t (hSU ht)).fderiv, norm_smul]

/-- A function of `Gauss1 U` times a function of `Poly1 U` is in `Gauss1 U`. -/
theorem mul_poly1 {W q : X × M → ℂ} (hW : Gauss1 U W) (hq : Poly1 U q) :
    Gauss1 U (fun p => W p * q p) := by
  refine ⟨fun x t ht => (hW.1 x t ht).fun_mul (hq.1 x t ht), fun S hS hSU =>
    ⟨GaussOn.of_norm_le_mul (hW.2 S hS hSU).1 (hq.2 S hS hSU).1
      fun x t _ => (norm_mul _ _).le, ?_⟩⟩
  have h1 : GaussOn S (fun p => W p • fderiv ℝ q p) :=
    GaussOn.of_norm_le_mul (hW.2 S hS hSU).1 (hq.2 S hS hSU).2
      fun x t _ => (norm_smul _ _).le
  have h2 : GaussOn S (fun p => q p • fderiv ℝ W p) :=
    GaussOn.of_norm_le_mul (hW.2 S hS hSU).2 (hq.2 S hS hSU).1
      fun x t _ => by rw [norm_smul, mul_comm]
  exact (h1.add h2).congr fun x t ht =>
    fderiv_fun_mul (hW.1 x t (hSU ht)) (hq.1 x t (hSU ht))

theorem add {f g : X × M → ℂ} (hf : Gauss1 U f) (hg : Gauss1 U g) :
    Gauss1 U (fun p => f p + g p) :=
  ⟨fun x t ht => (hf.1 x t ht).fun_add (hg.1 x t ht), fun S hS hSU =>
    ⟨(hf.2 S hS hSU).1.add (hg.2 S hS hSU).1,
      ((hf.2 S hS hSU).2.add (hg.2 S hS hSU).2).congr fun x t ht =>
        fderiv_fun_add (hf.1 x t (hSU ht)) (hg.1 x t (hSU ht))⟩⟩

theorem zero : Gauss1 U (fun _ : X × M => (0 : ℂ)) :=
  ⟨fun _ _ _ => differentiableAt_const _, fun _ _ _ =>
    ⟨⟨0, 1, 0, one_pos, fun x t _ => by simp⟩, ⟨0, 1, 0, one_pos, fun x t _ => by simp⟩⟩⟩

theorem sum {κ : Type*} (s : Finset κ) (F : κ → X × M → ℂ) (h : ∀ k ∈ s, Gauss1 U (F k)) :
    Gauss1 U (fun p => ∑ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Gauss1 U (fun _ : X × M => (0 : ℂ)))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

/-- A function `b` of `Poly1 U` which vanishes, with its derivative, outside a region `R` of
the fibre, times a constant times the exponential of a function of `Poly1 U` which has a
Gaussian bound over `R`: the product is in `Gauss1 U`. -/
theorem of_supported (κ : ℂ) {u b : X × M → ℂ} (R : Set X) (hu : Poly1 U u) (hb : Poly1 U b)
    (hb0 : ∀ x, x ∉ R → ∀ t ∈ U, b (x, t) = 0 ∧ fderiv ℝ b (x, t) = 0)
    (hW : ∀ S, IsCompact S → S ⊆ U → ∃ B c C : ℝ, 0 < c ∧ ∀ x ∈ R, ∀ t ∈ S,
      ‖κ * Complex.exp (u (x, t))‖ ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) :
    Gauss1 U (fun p => b p * (κ * Complex.exp (u p))) := by
  classical
  set W : X × M → ℂ := fun p => κ * Complex.exp (u p) with hWdef
  have hd : ∀ x, ∀ t ∈ U, HasFDerivAt W (W (x, t) • fderiv ℝ u (x, t)) (x, t) := fun x t ht => by
    have h := ((hu.1 x t ht).hasFDerivAt.cexp).const_mul κ
    rwa [smul_smul] at h
  refine ⟨fun x t ht => (hb.1 x t ht).fun_mul (hd x t ht).differentiableAt, fun S hS hSU => ?_⟩
  -- the weight cut off outside the region
  set WR : X × M → ℂ := fun p => if p.1 ∈ R then W p else 0 with hWR
  have hWRg : GaussOn S WR := by
    obtain ⟨B, c, C, hc, h⟩ := hW S hS hSU
    refine ⟨B, c, max C 0, hc, fun x t ht => ?_⟩
    by_cases hx : x ∈ R
    · simp only [hWR, hx, ↓reduceIte]
      exact (h x hx t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · simp only [hWR, hx, ↓reduceIte, norm_zero]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hval : GaussOn S (fun p => b p * W p) :=
    GaussOn.of_norm_le_mul hWRg (hb.2 S hS hSU).1 fun x t ht => by
      by_cases hx : x ∈ R
      · simp only [hWR, hx, ↓reduceIte]
        rw [norm_mul, mul_comm]
      · rw [(hb0 x hx t (hSU ht)).1]
        simp
  refine ⟨hval, ?_⟩
  have h1 : GaussOn S (fun p => b p • (W p • fderiv ℝ u p)) :=
    GaussOn.of_norm_le_mul hval (hu.2 S hS hSU).2 fun x t _ => by
      rw [smul_smul, norm_smul]
  have h2 : GaussOn S (fun p => W p • fderiv ℝ b p) :=
    GaussOn.of_norm_le_mul hWRg (hb.2 S hS hSU).2 fun x t ht => by
      by_cases hx : x ∈ R
      · simp only [hWR, hx, ↓reduceIte]
        rw [norm_smul]
      · rw [norm_smul, (hb0 x hx t (hSU ht)).2, norm_zero, mul_zero, mul_zero]
  refine (h1.add h2).congr fun x t ht => ?_
  rw [fderiv_fun_mul (hb.1 x t (hSU ht)) (hd x t (hSU ht)).differentiableAt,
    (hd x t (hSU ht)).fderiv]

/-- A function of `Gauss1 U` is dominated along the fibre near each point of the open
set `U`. -/
theorem fibreDominated [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ M] {μ : Measure X} [μ.IsAddHaarMeasure] (hU : IsOpen U)
    {f : X × M → ℂ} (hf : Gauss1 U f) {t₀ : M} (ht₀ : t₀ ∈ U) : FibreDominated μ f t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  have hsub : Metric.closedBall t₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨⟨B, c, C, hc, h1⟩, ⟨B', c', C', hc', h2⟩⟩ :=
    hf.2 _ (isCompact_closedBall t₀ (ε / 2)) hsub
  refine ⟨ε / 2, fun x => |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)
      + |C'| * Real.exp (B' * ‖x‖ - c' * ‖x‖ ^ 2), half_pos hε,
    ((integrable_exp_norm μ B hc).const_mul _).add ((integrable_exp_norm μ B' hc').const_mul _),
    fun x t ht => ?_⟩
  have ht' : t ∈ Metric.closedBall t₀ (ε / 2) := Metric.ball_subset_closedBall ht
  have hE : 0 ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hE' : 0 ≤ |C'| * Real.exp (B' * ‖x‖ - c' * ‖x‖ ^ 2) :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨hf.1 x t (hsub ht'), ?_, ?_⟩
  · calc ‖f (x, t)‖ ≤ C * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) := h1 x t ht'
      _ ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_right hE'
  · calc ‖fderiv ℝ f (x, t)‖ ≤ C' * Real.exp (B' * ‖x‖ - c' * ‖x‖ ^ 2) := h2 x t ht'
      _ ≤ |C'| * Real.exp (B' * ‖x‖ - c' * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le
      _ ≤ _ := le_add_of_nonneg_left hE

/-- A function of `Gauss1 U` times `exp(A ‖x‖)` is integrable along the fibre over a point of
`U`. -/
theorem integrable_norm_mul_exp [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {f : X × M → ℂ} (hf : Gauss1 U f) {t₀ : M}
    (ht₀ : t₀ ∈ U) (A : ℝ) :
    Integrable (fun x => ‖f (x, t₀)‖ * Real.exp (A * ‖x‖)) μ := by
  obtain ⟨B, c, C, hc, hb⟩ :=
    (hf.2 {t₀} isCompact_singleton (Set.singleton_subset_iff.mpr ht₀)).1
  have hcont : Continuous fun x => f (x, t₀) :=
    continuous_fibre_of_differentiableAt fun x => hf.1 x t₀ ht₀
  refine ((integrable_exp_norm μ (B + A) hc).const_mul |C|).mono'
    (hcont.norm.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_norm))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 : ‖f (x, t₀)‖ ≤ |C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2) :=
    (hb x t₀ (Set.mem_singleton t₀)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  calc ‖f (x, t₀)‖ * Real.exp (A * ‖x‖)
      ≤ (|C| * Real.exp (B * ‖x‖ - c * ‖x‖ ^ 2)) * Real.exp (A * ‖x‖) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = |C| * Real.exp ((B + A) * ‖x‖ - c * ‖x‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- A function of `Gauss1 U` is integrable along the fibre over a point of `U`. -/
theorem integrable_fibre [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {f : X × M → ℂ} (hf : Gauss1 U f) {t₀ : M}
    (ht₀ : t₀ ∈ U) : Integrable (fun x => f (x, t₀)) μ := by
  have h := hf.integrable_norm_mul_exp (μ := μ) ht₀ 0
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  exact (integrable_norm_iff (continuous_fibre_of_differentiableAt
    fun x => hf.1 x t₀ ht₀).aestronglyMeasurable).mp h

end Gauss1

namespace Form

variable {J : Type*} [LinearOrder J] [Fintype J] {U : Set M}

/-- All coefficient functions of the form are in `Poly1 U`. -/
def PolyCoeff (U : Set M) (ω : Form (X × M) J) : Prop :=
  ∀ K, Poly1 U (coeff K ω)

theorem PolyCoeff.const (c : Grassmann J) : PolyCoeff U (fun _ : X × M => c) :=
  fun _ => Poly1.const _

theorem PolyCoeff.mul {ω η : Form (X × M) J} (hω : PolyCoeff U ω) (hη : PolyCoeff U η) :
    PolyCoeff U (ω * η) := by
  intro K
  rw [mul_eq_sum ω η, coeff_sum_smul]
  exact Poly1.sum _ _ fun p _ => ((hω p.1).mul (hη p.2)).mul (Poly1.const _)

theorem PolyCoeff.list_prod (L : List (Form (X × M) J)) (h : ∀ u ∈ L, PolyCoeff U u) :
    PolyCoeff U L.prod := by
  induction L with
  | nil => exact PolyCoeff.const 1
  | cons u L ih =>
    rw [List.prod_cons]
    exact (h u List.mem_cons_self).mul (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- The differential of a function of `Poly2 U` has coefficients in `Poly1 U`. -/
theorem PolyCoeff.d_ofFun (hU : IsOpen U) {f : X × M → ℂ} (hf : Poly2 U f)
    (F : Frame (X × M) J) : PolyCoeff U (d F (ofFun f)) := by
  intro K
  have h : Poly1 U (fun p => ∑ j, F.deriv j f p * Grassmann.coeff K (Grassmann.θ j)) :=
    Poly1.sum _ _ fun j _ => (hf.frameDeriv F j).mul (Poly1.const _)
  refine h.congr hU fun x t ht => ?_
  change Grassmann.coeff K (d F (ofFun f) (x, t)) = _
  rw [HTProof.Form.d_ofFun F (hf.1.1 x t ht)]
  simp [map_sum]

/-- A constant linear functional of a form with coefficients in `Poly1 U` is in `Poly1 U`. -/
theorem PolyCoeff.linear_apply {Q : Form (X × M) J} (hQ : PolyCoeff U Q)
    (l : Grassmann J →ₗ[ℂ] ℂ) : Poly1 U (fun p => l (Q p)) := by
  have hfun : (fun p => l (Q p)) = fun p => ∑ K, coeff K Q p * l (Grassmann.monomial K) := by
    funext p
    conv_lhs => rw [eq_sum_coeff Q p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun K _ => by rw [map_smul, smul_eq_mul]
  rw [hfun]
  exact Poly1.sum _ _ fun K _ => (hQ K).mul (Poly1.const _)

/-- The coefficients of a function of `Gauss1 U` times a form with coefficients in `Poly1 U`
are in `Gauss1 U`. -/
theorem gauss1_coeff_ofFun_mul {W : X × M → ℂ} {Q : Form (X × M) J} (hW : Gauss1 U W)
    (hQ : PolyCoeff U Q) (K : Finset J) : Gauss1 U (coeff K (ofFun W * Q)) := by
  have h : coeff K (ofFun W * Q) = fun p => W p * coeff K Q p := by
    funext p
    simp [coeff, ofFun, Algebra.algebraMap_eq_smul_one]
  rw [h]
  exact hW.mul_poly1 (hQ K)

end Form

end Classes

end HTProof

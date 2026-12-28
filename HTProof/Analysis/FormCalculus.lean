module

public import HTProof.Analysis.Grassmann
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The calculus of forms with values in a Grassmann algebra

Layer A of `SPEC.md`: no graph and no field appears here.

The derivative of the coefficients of a form along a direction of a frame is computed for finite
combinations of constant elements with function coefficients, and for products. The main results
are the Leibniz rule `Form.mapCoeff_deriv_mul`, the rule `Form.dOn_mul_of_ι` for the differential
of a one-form times a form, and `Form.d_list_prod_eq_zero`: an ordered product of closed
one-forms is closed.
-/

@[expose] public section

namespace HTProof

/-- A combination of two generators is the image of a vector. -/
theorem Grassmann.smul_θ_sub_smul_θ {J : Type*} [LinearOrder J] (c c' : ℂ) (i j : J) :
    ∃ v, c • Grassmann.θ i - c' • Grassmann.θ j = ExteriorAlgebra.ι ℂ v :=
  ⟨c • Pi.single i 1 - c' • Pi.single j 1, by simp [Grassmann.θ, map_sub, map_smul]⟩

namespace Frame

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E J) (j : J)

/-- The derivative of a constant function vanishes. -/
theorem deriv_const (c : ℂ) (x : E) : F.deriv j (fun _ => c) x = 0 := by
  simp [Frame.deriv]

/-- The derivative of a function times a constant. -/
theorem deriv_mul_const {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    F.deriv j (fun y => f y * c) x = F.deriv j f x * c := by
  simp only [Frame.deriv, fderiv_mul_const hf c, smul_apply, smul_eq_mul]
  ring

/-- The Leibniz rule for the derivative of a product of functions. -/
theorem deriv_mul {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    F.deriv j (fun y => f y * g y) x = F.deriv j f x * g x + f x * F.deriv j g x := by
  simp only [Frame.deriv, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- The derivative of a finite sum of functions. -/
theorem deriv_sum {κ : Type*} (s : Finset κ) (f : κ → E → ℂ) {x : E}
    (h : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    F.deriv j (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, F.deriv j (f k) x := by
  simp only [Frame.deriv, fderiv_fun_sum h, sum_apply, Finset.mul_sum,
    Finset.sum_add_distrib]

/-- The derivative of a difference of functions. -/
theorem deriv_sub {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    F.deriv j (fun y => f y - g y) x = F.deriv j f x - F.deriv j g x := by
  simp only [Frame.deriv, fderiv_fun_sub hf hg, sub_apply]
  ring

/-- The derivative of a function with a given Fréchet derivative. -/
theorem deriv_of_hasFDerivAt {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E} (h : HasFDerivAt f f' x) :
    F.deriv j f x = f' (F.re j) + Complex.I * f' (F.im j) := by
  simp only [Frame.deriv, h.fderiv]

end Frame

namespace Form

variable {E J : Type*} [LinearOrder J] [Fintype J]

/-- A form is recovered from its coefficient functions. -/
theorem ofCoeff_coeff (ω : Form E J) : ofCoeff (fun I => coeff I ω) = ω := by
  funext x
  simp only [ofCoeff, coeff, Grassmann.coeff, Module.Basis.coord_apply]
  exact Grassmann.monomial.sum_repr (ω x)

/-- The coefficient functions of `Form.ofCoeff c` are the functions `c`. -/
theorem coeff_ofCoeff (c : Finset J → E → ℂ) (I : Finset J) : coeff I (ofCoeff c) = c I := by
  funext x
  simp [ofCoeff, coeff, Grassmann.coeff, Finsupp.single_apply]

/-- The expansion of a form in monomials. -/
theorem eq_sum_coeff (ω : Form E J) (y : E) :
    ω y = ∑ I, coeff I ω y • Grassmann.monomial I :=
  (congrFun (ofCoeff_coeff ω) y).symm

/-- The coefficient functions of a finite combination of constant elements. -/
theorem coeff_sum_smul {κ : Type*} (s : Finset κ) (f : κ → E → ℂ) (c : κ → Grassmann J)
    (I : Finset J) :
    coeff I (fun y => ∑ k ∈ s, f k y • c k)
      = fun y => ∑ k ∈ s, f k y * Grassmann.coeff I (c k) := by
  funext y
  simp [coeff, map_sum]

/-- A product of two forms as a combination of products of monomials. -/
theorem mul_eq_sum (ω η : Form E J) :
    ω * η = fun y => ∑ p : Finset J × Finset J,
      (coeff p.1 ω y * coeff p.2 η y) • (Grassmann.monomial p.1 * Grassmann.monomial p.2) := by
  funext y
  rw [Pi.mul_apply, Fintype.sum_prod_type]
  conv_lhs => rw [eq_sum_coeff ω y, eq_sum_coeff η y, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All coefficient functions of the form are differentiable at `x`. -/
def DiffAt (ω : Form E J) (x : E) : Prop :=
  ∀ I, DifferentiableAt ℝ (coeff I ω) x

/-- A finite combination of constant elements with differentiable coefficients. -/
theorem diffAt_sum_smul {κ : Type*} (s : Finset κ) (f : κ → E → ℂ) (c : κ → Grassmann J)
    {x : E} (h : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    DiffAt (fun y => ∑ k ∈ s, f k y • c k) x := by
  intro I
  rw [coeff_sum_smul]
  exact DifferentiableAt.fun_sum fun k hk => (h k hk).mul_const _

/-- The derivative of a finite combination of constant elements is taken on the coefficients. -/
theorem mapCoeff_deriv_sum_smul (F : Frame E J) (j : J) {κ : Type*} (s : Finset κ)
    (f : κ → E → ℂ) (c : κ → Grassmann J) {x : E}
    (h : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    mapCoeff (F.deriv j) (fun y => ∑ k ∈ s, f k y • c k) x
      = ∑ k ∈ s, F.deriv j (f k) x • c k := by
  have key : ∀ I : Finset J, F.deriv j (coeff I (fun y => ∑ k ∈ s, f k y • c k)) x
      = ∑ k ∈ s, F.deriv j (f k) x * Grassmann.coeff I (c k) := by
    intro I
    rw [coeff_sum_smul, Frame.deriv_sum F j s _ (fun k hk => (h k hk).mul_const _)]
    exact Finset.sum_congr rfl fun k hk => Frame.deriv_mul_const F j (h k hk) _
  simp only [mapCoeff, ofCoeff, key, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  simp only [Grassmann.coeff, Module.Basis.coord_apply]
  exact Grassmann.monomial.sum_repr (c k)

/-- The derivative of a function times a constant element. -/
theorem mapCoeff_deriv_smul_const (F : Frame E J) (j : J) {f : E → ℂ} (c : Grassmann J) {x : E}
    (hf : DifferentiableAt ℝ f x) :
    mapCoeff (F.deriv j) (fun y => f y • c) x = F.deriv j f x • c := by
  have h := mapCoeff_deriv_sum_smul F j ({()} : Finset Unit) (fun _ => f) (fun _ => c)
    (x := x) (fun _ _ => hf)
  simpa using h

/-- A function times a constant element has differentiable coefficients. -/
theorem diffAt_smul_const {f : E → ℂ} (c : Grassmann J) {x : E} (hf : DifferentiableAt ℝ f x) :
    DiffAt (fun y => f y • c) x := by
  have h := diffAt_sum_smul ({()} : Finset Unit) (fun _ => f) (fun _ => c) (x := x)
    (fun _ _ => hf)
  simpa using h

/-- A constant form has differentiable coefficients. -/
theorem diffAt_const (c : Grassmann J) (x : E) : DiffAt (fun _ : E => c) x := by
  have h := diffAt_smul_const (f := fun _ : E => (1 : ℂ)) c (x := x) (differentiableAt_const _)
  simpa using h

/-- The derivative of a constant form vanishes. -/
theorem mapCoeff_deriv_const (F : Frame E J) (j : J) (c : Grassmann J) (x : E) :
    mapCoeff (F.deriv j) (fun _ : E => c) x = 0 := by
  have h := mapCoeff_deriv_smul_const F j (f := fun _ : E => (1 : ℂ)) c (x := x)
    (differentiableAt_const _)
  simpa [Frame.deriv_const] using h

/-- A product of forms with differentiable coefficients has differentiable coefficients. -/
theorem diffAt_mul {ω η : Form E J} {x : E} (hω : DiffAt ω x) (hη : DiffAt η x) :
    DiffAt (ω * η) x := by
  rw [mul_eq_sum ω η]
  exact diffAt_sum_smul _ _ _ fun p _ => (hω p.1).fun_mul (hη p.2)

/-- The Leibniz rule for the derivative of the coefficients of a product of forms. -/
theorem mapCoeff_deriv_mul (F : Frame E J) (j : J) {ω η : Form E J} {x : E} (hω : DiffAt ω x)
    (hη : DiffAt η x) :
    mapCoeff (F.deriv j) (ω * η) x
      = mapCoeff (F.deriv j) ω x * η x + ω x * mapCoeff (F.deriv j) η x := by
  rw [mul_eq_sum ω η, mapCoeff_deriv_sum_smul F j Finset.univ _ _
    (fun p _ => (hω p.1).fun_mul (hη p.2))]
  have h1 : mapCoeff (F.deriv j) ω x * η x
      = ∑ p : Finset J × Finset J, (F.deriv j (coeff p.1 ω) x * coeff p.2 η x)
          • (Grassmann.monomial p.1 * Grassmann.monomial p.2) := by
    rw [Fintype.sum_prod_type, eq_sum_coeff η x]
    simp only [mapCoeff, ofCoeff, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : ω x * mapCoeff (F.deriv j) η x
      = ∑ p : Finset J × Finset J, (coeff p.1 ω x * F.deriv j (coeff p.2 η) x)
          • (Grassmann.monomial p.1 * Grassmann.monomial p.2) := by
    rw [Fintype.sum_prod_type, eq_sum_coeff ω x]
    simp only [mapCoeff, ofCoeff, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Frame.deriv_mul F j (hω p.1) (hη p.2), add_smul]

/-- The differential of a one-form times a form: `d(u ω) = du ω - u dω`, at a point where `u`
is the image of a vector. -/
theorem dOn_mul_of_ι (F : Frame E J) (s : Finset J) {u ω : Form E J} {x : E} (hu : DiffAt u x)
    (hω : DiffAt ω x) (h1 : ∃ v, u x = ExteriorAlgebra.ι ℂ v) :
    dOn F s (u * ω) x = dOn F s u x * ω x - u x * dOn F s ω x := by
  obtain ⟨v, hv⟩ := h1
  simp only [dOn, mapCoeff_deriv_mul F _ hu hω, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hswap : Grassmann.θ j * ExteriorAlgebra.ι ℂ v
        = -(ExteriorAlgebra.ι ℂ v * Grassmann.θ j) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (Pi.single j (1 : ℂ)) v)
    rw [hv, ← mul_assoc, hswap, neg_mul, mul_assoc]

/-- An ordered product of closed one-forms is closed. Each factor has differentiable
coefficients at `x`, is the image of a vector at `x`, and has vanishing differential at `x`. -/
theorem d_list_prod_eq_zero (F : Frame E J) (L : List (Form E J)) {x : E}
    (h : ∀ u ∈ L, DiffAt u x ∧ (∃ v, u x = ExteriorAlgebra.ι ℂ v) ∧ d F u x = 0) :
    DiffAt L.prod x ∧ d F L.prod x = 0 := by
  induction L with
  | nil =>
    refine ⟨diffAt_const 1 x, ?_⟩
    simp only [List.prod_nil, d, dOn]
    have h0 : ∀ j, mapCoeff (F.deriv j) (1 : Form E J) x = 0 :=
      fun j => mapCoeff_deriv_const F j 1 x
    simp [h0]
  | cons u L ih =>
    have hu := h u List.mem_cons_self
    have hL := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [List.prod_cons]
    refine ⟨diffAt_mul hu.1 hL.1, ?_⟩
    have h1 : dOn F Finset.univ u x = 0 := hu.2.2
    have h2 : dOn F Finset.univ L.prod x = 0 := hL.2
    rw [d, dOn_mul_of_ι F _ hu.1 hL.1 hu.2.1, h1, h2]
    simp

omit [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A function, as a form of degree zero, is the function times the unit. -/
theorem ofFun_eq (f : E → ℂ) : (ofFun f : Form E J) = fun y => f y • (1 : Grassmann J) := by
  funext y
  simp [ofFun, Algebra.algebraMap_eq_smul_one]

/-- A differentiable function is a form with differentiable coefficients. -/
theorem diffAt_ofFun {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) :
    DiffAt (ofFun f : Form E J) x := by
  rw [ofFun_eq]
  exact diffAt_smul_const 1 hf

/-- The derivative of the coefficients of a function. -/
theorem mapCoeff_deriv_ofFun (F : Frame E J) (j : J) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    mapCoeff (F.deriv j) (ofFun f : Form E J) x = F.deriv j f x • (1 : Grassmann J) := by
  rw [ofFun_eq]
  exact mapCoeff_deriv_smul_const F j 1 hf

/-- The differential of a function: `df = ∑ⱼ (Dⱼ f) θⱼ`. -/
theorem d_ofFun (F : Frame E J) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) :
    d F (ofFun f : Form E J) x = ∑ j, F.deriv j f x • Grassmann.θ j := by
  simp only [d, dOn, mapCoeff_deriv_ofFun F _ hf, mul_smul_comm, mul_one]

/-- The differential of a function times a form: `d(f ω) = df ω + f dω`. -/
theorem d_ofFun_mul (F : Frame E J) {f : E → ℂ} {ω : Form E J} {x : E}
    (hf : DifferentiableAt ℝ f x) (hω : DiffAt ω x) :
    d F (ofFun f * ω) x = d F (ofFun f) x * ω x + f x • d F ω x := by
  simp only [d, dOn, mapCoeff_deriv_mul F _ (diffAt_ofFun hf) hω, mapCoeff_deriv_ofFun F _ hf,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [ofFun, Algebra.algebraMap_eq_smul_one]

/-- The derivative of the coefficients at `x` depends only on the form near `x`. -/
theorem mapCoeff_deriv_congr (F : Frame E J) (j : J) {ω η : Form E J} {x : E}
    (h : ω =ᶠ[nhds x] η) :
    mapCoeff (F.deriv j) ω x = mapCoeff (F.deriv j) η x := by
  simp only [mapCoeff, ofCoeff]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hc : coeff I ω =ᶠ[nhds x] coeff I η := h.mono fun y hy => by simp only [coeff, hy]
  simp only [Frame.deriv, hc.fderiv_eq]

/-- The differential at `x` depends only on the form near `x`. -/
theorem d_congr (F : Frame E J) {ω η : Form E J} {x : E} (h : ω =ᶠ[nhds x] η) :
    d F ω x = d F η x := by
  simp only [d, dOn, mapCoeff_deriv_congr F _ h]

/-- The differential of the differential of a twice continuously differentiable function
vanishes. -/
theorem d_d_ofFun (F : Frame E J) {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    d F (d F (ofFun f : Form E J)) x = 0 := by
  have hd : ∀ᶠ q in nhds x, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have h1 : d F (ofFun f : Form E J) =ᶠ[nhds x] fun q => ∑ k, F.deriv k f q • Grassmann.θ k :=
    hd.mono fun q hq => d_ofFun F hq
  rw [d_congr F h1]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set f'' := fderiv ℝ (fderiv ℝ f) x with hf''
  have hsymm : ∀ u v, f'' u v = f'' v u :=
    fun u v => (hf.isSymmSndFDerivAt (by simp)).eq u v
  have hk : ∀ k, HasFDerivAt (F.deriv k f)
      (f''.flip (F.re k) + Complex.I • f''.flip (F.im k)) x := by
    intro k
    have ha : ∀ v : E, HasFDerivAt (fun q => fderiv ℝ f q v) (f''.flip v) x := by
      intro v
      have := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
      simpa using this
    exact (ha (F.re k)).add ((ha (F.im k)).const_smul Complex.I)
  simp only [d, dOn, mapCoeff_deriv_sum_smul F _ Finset.univ _ _
    (fun k _ => (hk k).differentiableAt), Finset.mul_sum, mul_smul_comm]
  have hS : ∀ j k, F.deriv j (F.deriv k f) x = F.deriv k (F.deriv j f) x := by
    intro j k
    rw [Frame.deriv_of_hasFDerivAt F j (hk k), Frame.deriv_of_hasFDerivAt F k (hk j)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hsymm (F.re j) (F.re k), hsymm (F.re j) (F.im k), hsymm (F.im j) (F.re k),
      hsymm (F.im j) (F.im k)]
    ring
  have hθ : ∀ j k : J, Grassmann.θ k * Grassmann.θ j = -(Grassmann.θ j * Grassmann.θ k) := by
    intro j k
    have h := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (Pi.single k (1 : ℂ) : J → ℂ)
      (Pi.single j (1 : ℂ) : J → ℂ)
    exact eq_neg_of_add_eq_zero_left h
  have key : (∑ j, ∑ k, F.deriv j (F.deriv k f) x • (Grassmann.θ j * Grassmann.θ k))
      = -(∑ j, ∑ k, F.deriv j (F.deriv k f) x • (Grassmann.θ j * Grassmann.θ k)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hS k j, hθ j k, smul_neg]
  have h2 : (2 : ℂ) • (∑ j, ∑ k, F.deriv j (F.deriv k f) x • (Grassmann.θ j * Grassmann.θ k))
      = 0 := by
    rw [two_smul]
    nth_rewrite 2 [key]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Differentiability of the coefficients at `x` depends only on the form near `x`. -/
theorem diffAt_congr {ω η : Form E J} {x : E} (h : ω =ᶠ[nhds x] η) (hη : DiffAt η x) :
    DiffAt ω x := by
  intro I
  have hc : coeff I ω =ᶠ[nhds x] coeff I η := h.mono fun y hy => by simp only [coeff, hy]
  exact (hη I).congr_of_eventuallyEq hc

/-- The differential of a twice continuously differentiable function has differentiable
coefficients. -/
theorem diffAt_d_ofFun (F : Frame E J) {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    DiffAt (d F (ofFun f : Form E J)) x := by
  have hd : ∀ᶠ q in nhds x, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have h1 : d F (ofFun f : Form E J) =ᶠ[nhds x] fun q => ∑ k, F.deriv k f q • Grassmann.θ k :=
    hd.mono fun q hq => d_ofFun F hq
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine diffAt_congr h1 (diffAt_sum_smul _ _ _ fun k _ => ?_)
  unfold Frame.deriv
  exact (hf'.clm_apply (differentiableAt_const _)).fun_add
    ((hf'.clm_apply (differentiableAt_const _)).const_mul _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A constant linear map applied to a form, as a combination of constant elements. -/
theorem linear_comp_eq_sum (L : Grassmann J →ₗ[ℂ] Grassmann J) (ω : Form E J) :
    (fun y => L (ω y)) = fun y => ∑ I, coeff I ω y • L (Grassmann.monomial I) := by
  funext y
  conv_lhs => rw [eq_sum_coeff ω y]
  simp [map_sum]

/-- A constant linear map preserves differentiability of the coefficients. -/
theorem diffAt_linear (L : Grassmann J →ₗ[ℂ] Grassmann J) {ω : Form E J} {x : E}
    (hω : DiffAt ω x) : DiffAt (fun y => L (ω y)) x := by
  rw [linear_comp_eq_sum]
  exact diffAt_sum_smul _ _ _ fun I _ => hω I

/-- The derivative of the coefficients commutes with a constant linear map. -/
theorem mapCoeff_deriv_linear (F : Frame E J) (j : J) (L : Grassmann J →ₗ[ℂ] Grassmann J)
    {ω : Form E J} {x : E} (hω : DiffAt ω x) :
    mapCoeff (F.deriv j) (fun y => L (ω y)) x = L (mapCoeff (F.deriv j) ω x) := by
  rw [linear_comp_eq_sum, mapCoeff_deriv_sum_smul F j Finset.univ _ _ (fun I _ => hω I)]
  simp only [mapCoeff, ofCoeff, map_sum, map_smul]

/-- The derivative of the coefficients of the negative of a form. No differentiability is
needed. -/
theorem mapCoeff_deriv_neg (F : Frame E J) (j : J) (ω : Form E J) (x : E) :
    mapCoeff (F.deriv j) (fun y => -ω y) x = -mapCoeff (F.deriv j) ω x := by
  have hc : ∀ I, coeff I (fun y => -ω y) = fun y => -coeff I ω y := fun I => by
    funext y
    simp [coeff]
  simp only [mapCoeff, ofCoeff, hc, Frame.deriv, fderiv_fun_neg, neg_apply,
    ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  ring

/-- The differential of the negative of a form. No differentiability is needed. -/
theorem d_neg (F : Frame E J) (ω : Form E J) (x : E) :
    d F (fun y => -ω y) x = -d F ω x := by
  simp only [d, dOn, mapCoeff_deriv_neg, mul_neg, Finset.sum_neg_distrib]

/-- The differential of the negative of a function. No differentiability is needed. -/
theorem d_ofFun_neg (F : Frame E J) (f : E → ℂ) :
    d F (ofFun fun y => -f y : Form E J) = fun x => -d F (ofFun f) x := by
  funext x
  have h : (ofFun fun y => -f y : Form E J) = fun y => -(ofFun f : Form E J) y := by
    funext y
    simp [ofFun]
  rw [h]
  exact d_neg F _ x

/-- A finite sum of forms with differentiable coefficients has differentiable coefficients. -/
theorem diffAt_sum {κ : Type*} (s : Finset κ) (ω : κ → Form E J) {x : E}
    (h : ∀ k ∈ s, DiffAt (ω k) x) : DiffAt (fun y => ∑ k ∈ s, ω k y) x := by
  intro I
  have hc : coeff I (fun y => ∑ k ∈ s, ω k y) = fun y => ∑ k ∈ s, coeff I (ω k) y := by
    funext y
    simp [coeff, map_sum]
  rw [hc]
  exact DifferentiableAt.fun_sum fun k hk => h k hk I

/-- The derivative of the coefficients of a finite sum of forms. -/
theorem mapCoeff_deriv_sum (F : Frame E J) (j : J) {κ : Type*} (s : Finset κ)
    (ω : κ → Form E J) {x : E} (h : ∀ k ∈ s, DiffAt (ω k) x) :
    mapCoeff (F.deriv j) (fun y => ∑ k ∈ s, ω k y) x
      = ∑ k ∈ s, mapCoeff (F.deriv j) (ω k) x := by
  have hc : ∀ I, coeff I (fun y => ∑ k ∈ s, ω k y) = fun y => ∑ k ∈ s, coeff I (ω k) y :=
    fun I => by
      funext y
      simp [coeff, map_sum]
  simp only [mapCoeff, ofCoeff, hc, Frame.deriv_sum F j s _ (fun k hk => h k hk _),
    Finset.sum_smul]
  exact Finset.sum_comm

/-- The derivative of the coefficients of a difference of forms. -/
theorem mapCoeff_deriv_sub (F : Frame E J) (j : J) {ω η : Form E J} {x : E} (hω : DiffAt ω x)
    (hη : DiffAt η x) :
    mapCoeff (F.deriv j) (ω - η) x
      = mapCoeff (F.deriv j) ω x - mapCoeff (F.deriv j) η x := by
  have hc : ∀ I, coeff I (ω - η) = fun y => coeff I ω y - coeff I η y := fun I => by
    funext y
    simp [coeff, map_sub]
  simp only [mapCoeff, ofCoeff, hc, Frame.deriv_sub F j (hω _) (hη _), sub_smul,
    Finset.sum_sub_distrib]

end Form

namespace Grassmann

variable {J : Type*} [LinearOrder J]

omit [LinearOrder J] in
/-- In a list of images of vectors, each element annihilates the ordered product of the list. -/
theorem mul_list_prod_eq_zero (l : List (Grassmann J))
    (hl : ∀ b ∈ l, ∃ v, b = ExteriorAlgebra.ι ℂ v) {a : Grassmann J} (ha : a ∈ l) :
    a * l.prod = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨va, hva⟩ := hl a ha
    obtain ⟨vb, hvb⟩ := hl b List.mem_cons_self
    rw [List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.mp ha with rfl | h
    · rw [hva, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hswap : a * b = -(b * a) := by
        rw [hva, hvb]
        exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap va vb)
      rw [hswap, neg_mul, mul_assoc, ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h,
        mul_zero, neg_zero]

end Grassmann

namespace Frame

variable {E J : Type*} [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The symbol of a derivative with respect to a frame: the one-form
`∑ⱼ (f'(re j) + i f'(im j)) θⱼ`. -/
noncomputable def sym (F : Frame E J) (f' : E →L[ℝ] ℂ) : Grassmann J :=
  ∑ j, (f' (F.re j) + Complex.I * f' (F.im j)) • Grassmann.θ j

theorem sym_zero (F : Frame E J) : F.sym 0 = 0 := by
  simp [sym]

theorem sym_add (F : Frame E J) (f' g' : E →L[ℝ] ℂ) : F.sym (f' + g') = F.sym f' + F.sym g' := by
  simp only [sym, add_apply, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem sym_smul (F : Frame E J) (z : ℂ) (f' : E →L[ℝ] ℂ) : F.sym (z • f') = z • F.sym f' := by
  simp only [sym, smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem sym_neg (F : Frame E J) (f' : E →L[ℝ] ℂ) : F.sym (-f') = -F.sym f' := by
  simp only [sym, neg_apply, ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem sym_sub (F : Frame E J) (f' g' : E →L[ℝ] ℂ) : F.sym (f' - g') = F.sym f' - F.sym g' := by
  rw [sub_eq_add_neg, sym_add, sym_neg, sub_eq_add_neg]

theorem sym_sum (F : Frame E J) {κ : Type*} (s : Finset κ) (f : κ → E →L[ℝ] ℂ) :
    F.sym (∑ k ∈ s, f k) = ∑ k ∈ s, F.sym (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sym_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, sym_add, ih]

/-- The symbol of a derivative is the image of a vector. -/
theorem sym_eq_ι (F : Frame E J) (f' : E →L[ℝ] ℂ) : ∃ v, F.sym f' = ExteriorAlgebra.ι ℂ v :=
  ⟨∑ j, (f' (F.re j) + Complex.I * f' (F.im j)) • Pi.single j 1, by
    simp [sym, Grassmann.θ, map_sum]⟩

/-- The vector of the symbol of a derivative: its components in the generators. -/
noncomputable def symVec (F : Frame E J) (f' : E →L[ℝ] ℂ) : J → ℂ :=
  fun j => f' (F.re j) + Complex.I * f' (F.im j)

/-- The symbol of a derivative is the image of its vector. -/
theorem sym_eq_ι_symVec (F : Frame E J) (f' : E →L[ℝ] ℂ) :
    F.sym f' = ExteriorAlgebra.ι ℂ (F.symVec f') := by
  have h : F.symVec f'
      = ∑ j, (f' (F.re j) + Complex.I * f' (F.im j)) • Pi.single j (1 : ℂ) := by
    funext k
    simp [symVec, Finset.sum_apply, Pi.single_apply]
  rw [h]
  simp [sym, Grassmann.θ, map_sum]

omit [LinearOrder J] [Fintype J] in
theorem symVec_add (F : Frame E J) (f' g' : E →L[ℝ] ℂ) :
    F.symVec (f' + g') = F.symVec f' + F.symVec g' := by
  funext j
  simp only [symVec, add_apply, Pi.add_apply]
  ring

omit [LinearOrder J] [Fintype J] in
theorem symVec_smul (F : Frame E J) (z : ℂ) (f' : E →L[ℝ] ℂ) :
    F.symVec (z • f') = z • F.symVec f' := by
  funext j
  simp only [symVec, smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [LinearOrder J] [Fintype J] in
theorem symVec_zero (F : Frame E J) : F.symVec 0 = 0 := by
  funext j
  simp [symVec]

omit [LinearOrder J] [Fintype J] in
theorem symVec_neg (F : Frame E J) (f' : E →L[ℝ] ℂ) : F.symVec (-f') = -F.symVec f' := by
  funext j
  simp only [symVec, neg_apply, Pi.neg_apply]
  ring

omit [LinearOrder J] [Fintype J] in
theorem symVec_sum (F : Frame E J) {κ : Type*} (s : Finset κ) (f : κ → E →L[ℝ] ℂ) :
    F.symVec (∑ k ∈ s, f k) = ∑ k ∈ s, F.symVec (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symVec_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, symVec_add, ih]

omit [LinearOrder J] [Fintype J] in
/-- The derivative along a direction of a frame is a component of the vector of the symbol of
the Fréchet derivative. -/
theorem deriv_eq_symVec (F : Frame E J) (j : J) (f : E → ℂ) (x : E) :
    F.deriv j f x = F.symVec (fderiv ℝ f x) j := rfl

omit [LinearOrder J] [Fintype J] in
theorem symVec_sub (F : Frame E J) (f' g' : E →L[ℝ] ℂ) :
    F.symVec (f' - g') = F.symVec f' - F.symVec g' := by
  funext j
  simp only [symVec, sub_apply, Pi.sub_apply]
  ring

end Frame

namespace Form

variable {E J : Type*} [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a function is the symbol of its derivative. -/
theorem d_ofFun_eq_sym (F : Frame E J) {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E}
    (h : HasFDerivAt f f' x) : d F (ofFun f : Form E J) x = F.sym f' := by
  rw [d_ofFun F h.differentiableAt]
  simp only [Frame.sym, Frame.deriv_of_hasFDerivAt _ _ h]

/-- A function times an ordered product of closed one-forms is closed when the differential of
the function lies in the span of the one-forms. This is the closedness of
`g(f₁, …, f_N) df₁ ⋯ df_N`. -/
theorem closed_of_span (F : Frame E J) (L : List (Form E J)) {W : E → ℂ} {x : E}
    (hL : ∀ u ∈ L, DiffAt u x ∧ (∃ v, u x = ExteriorAlgebra.ι ℂ v) ∧ d F u x = 0)
    (hW : DifferentiableAt ℝ W x)
    (hspan : d F (ofFun W : Form E J) x ∈ Submodule.span ℂ {b | ∃ u ∈ L, b = u x}) :
    d F (ofFun W * L.prod) x = 0 := by
  obtain ⟨hAd, hAc⟩ := d_list_prod_eq_zero F L hL
  rw [d_ofFun_mul F hW hAd, hAc, smul_zero, add_zero]
  have hvals : L.prod x = (L.map fun u => u x).prod := Pi.list_prod_apply x L
  rw [hvals]
  refine Submodule.span_induction (p := fun b _ => b * (L.map fun u => u x).prod = 0)
    ?_ ?_ ?_ ?_ hspan
  · rintro b ⟨u, hu, rfl⟩
    refine Grassmann.mul_list_prod_eq_zero _ ?_ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    exact (hL w hw).2.1
  · exact zero_mul _
  · intro a b _ _ ha hb
    rw [add_mul, ha, hb, add_zero]
  · intro c a _ ha
    rw [smul_mul_assoc, ha, smul_zero]

/-- The differential of a twice continuously differentiable function, as a factor for
`closed_of_span`: differentiable coefficients, the image of a vector, and closed. -/
theorem d_ofFun_facts (F : Frame E J) {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    DiffAt (d F (ofFun f : Form E J)) x
      ∧ (∃ v, d F (ofFun f : Form E J) x = ExteriorAlgebra.ι ℂ v)
      ∧ d F (d F (ofFun f : Form E J)) x = 0 := by
  have hd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  refine ⟨diffAt_d_ofFun F hf, ?_, d_d_ofFun F hf⟩
  rw [d_ofFun_eq_sym F hd.hasFDerivAt]
  exact F.sym_eq_ι _

/-- The differential of a product of functions. -/
theorem d_ofFun_mul_fun (F : Frame E J) {g h : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    d F (ofFun (fun y => g y * h y) : Form E J) x
      = g x • d F (ofFun h : Form E J) x + h x • d F (ofFun g : Form E J) x := by
  have hm : HasFDerivAt (fun y => g y * h y) (g x • fderiv ℝ h x + h x • fderiv ℝ g x) x :=
    hg.hasFDerivAt.mul hh.hasFDerivAt
  rw [d_ofFun_eq_sym F hm, d_ofFun_eq_sym F hh.hasFDerivAt, d_ofFun_eq_sym F hg.hasFDerivAt,
    F.sym_add, F.sym_smul, F.sym_smul]

/-- The function is differentiable at `x` and its differential there is the function times an
element of the submodule `S`: its logarithmic differential lies in `S`. -/
def LogDiffIn (F : Frame E J) (S : Submodule ℂ (Grassmann J)) (g : E → ℂ) (x : E) : Prop :=
  DifferentiableAt ℝ g x ∧ ∃ η ∈ S, d F (ofFun g : Form E J) x = g x • η

theorem LogDiffIn.d_mem {F : Frame E J} {S : Submodule ℂ (Grassmann J)} {g : E → ℂ} {x : E}
    (h : LogDiffIn F S g x) : d F (ofFun g : Form E J) x ∈ S := by
  obtain ⟨_, η, hη, he⟩ := h
  rw [he]
  exact S.smul_mem _ hη

theorem LogDiffIn.mul {F : Frame E J} {S : Submodule ℂ (Grassmann J)} {g h : E → ℂ} {x : E}
    (hg : LogDiffIn F S g x) (hh : LogDiffIn F S h x) :
    LogDiffIn F S (fun y => g y * h y) x := by
  obtain ⟨hgd, ηg, hηg, heg⟩ := hg
  obtain ⟨hhd, ηh, hηh, heh⟩ := hh
  refine ⟨hgd.fun_mul hhd, ηg + ηh, S.add_mem hηg hηh, ?_⟩
  rw [d_ofFun_mul_fun F hgd hhd, heg, heh, smul_smul, smul_smul, smul_add, mul_comm (h x)]
  abel

theorem LogDiffIn.prod {F : Frame E J} {S : Submodule ℂ (Grassmann J)} {x : E} {m : ℕ}
    (w : Fin m → E → ℂ) (h : ∀ e, LogDiffIn F S (w e) x) :
    LogDiffIn F S (fun y => ∏ e, w e y) x := by
  induction m with
  | zero =>
    refine ⟨by simp, 0, S.zero_mem, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, smul_zero]
    rw [d_ofFun_eq_sym F (hasFDerivAt_const (1 : ℂ) x), F.sym_zero]
  | succ m ih =>
    have hs := ih (fun e => w e.succ) (fun e => h e.succ)
    have h0 := h 0
    have := h0.mul hs
    simpa [Fin.prod_univ_succ] using this

omit [LinearOrder J] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An ordered product of functions times forms: the functions can be collected in front. -/
theorem prod_ofFn_ofFun_mul {m : ℕ} (w : Fin m → E → ℂ) (A : Fin m → Form E J) :
    (List.ofFn fun e => ofFun (w e) * A e).prod
      = ofFun (fun y => ∏ e, w e y) * (List.ofFn A).prod := by
  have key : ∀ (a b : ℂ) (X Y : Grassmann J),
      algebraMap ℂ (Grassmann J) a * X * (algebraMap ℂ (Grassmann J) b * Y)
        = algebraMap ℂ (Grassmann J) (a * b) * (X * Y) := by
    intro a b X Y
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc X, ← Algebra.commutes b X, mul_assoc]
  induction m with
  | zero =>
    funext y
    simp [ofFun]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun e => w e.succ) (fun e => A e.succ),
      List.ofFn_succ, List.prod_cons]
    funext y
    simp only [Pi.mul_apply, ofFun, Fin.prod_univ_succ]
    exact key _ _ _ _

end Form

end HTProof

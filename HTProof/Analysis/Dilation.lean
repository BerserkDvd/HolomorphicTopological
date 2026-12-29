module

public import HTProof.Analysis.Berezin
public import HTProof.Analysis.FormCalculus
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Dilations and the Euler vector field

Layer A of `SPEC.md`: no graph and no field appears here.

On a Grassmann algebra, `Grassmann.dilate c` multiplies every generator by `c`, and
`Grassmann.degree` is the operator `∑ⱼ θⱼ ∂/∂θⱼ`. A monomial of `k` generators is multiplied by
`c ^ k` and by `k`.

For forms on `ι → ℝ` in the differentials of the coordinates, the main result is
`Form.dilate_eq`: on an open cone, a closed form which is annihilated by contraction with the
Euler vector field `∑ₑ tₑ ∂/∂tₑ` is invariant under dilations.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J : Type*} [LinearOrder J] [Fintype J]

/-- The dilation of the generators by `c`: the algebra map with `θ j ↦ c θ j`. -/
noncomputable def dilate (c : ℂ) : Grassmann J →ₐ[ℂ] Grassmann J :=
  ExteriorAlgebra.map (c • LinearMap.id)

omit [LinearOrder J] [Fintype J] in
theorem dilate_ι (c : ℂ) (v : J → ℂ) :
    dilate c (ExteriorAlgebra.ι ℂ v) = c • ExteriorAlgebra.ι ℂ v := by
  simp [dilate, ExteriorAlgebra.map_apply_ι]

/-- The degree operator `∑ⱼ θⱼ ∂/∂θⱼ`. -/
noncomputable def degree : Grassmann J →ₗ[ℂ] Grassmann J :=
  ∑ j, LinearMap.mulLeft ℂ (θ j) ∘ₗ contract j

theorem degree_apply (a : Grassmann J) : degree a = ∑ j, θ j * contract j a := by
  simp [degree, LinearMap.sum_apply]

/-- A vector as a combination of the generators. -/
theorem ι_eq_sum (v : J → ℂ) : ExteriorAlgebra.ι ℂ v = ∑ j, v j • θ j := by
  have h : v = ∑ j, v j • (Pi.single j (1 : ℂ) : J → ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [θ, map_sum]

omit [LinearOrder J] [Fintype J] in
theorem contract_ι_mul (j : J) (v : J → ℂ) (a : Grassmann J) :
    contract j (ExteriorAlgebra.ι ℂ v * a) = v j • a - ExteriorAlgebra.ι ℂ v * contract j a := by
  simp only [contract]
  rw [CliffordAlgebra.contractLeft_ι_mul]
  rfl

/-- The degree operator is a derivation on products with a vector. -/
theorem degree_ι_mul (v : J → ℂ) (a : Grassmann J) :
    degree (ExteriorAlgebra.ι ℂ v * a)
      = ExteriorAlgebra.ι ℂ v * a + ExteriorAlgebra.ι ℂ v * degree a := by
  have hanti : ∀ j, θ j * ExteriorAlgebra.ι ℂ v = -(ExteriorAlgebra.ι ℂ v * θ j) := fun j =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp only [degree_apply, contract_ι_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∑ j, θ j * v j • a = ExteriorAlgebra.ι ℂ v * a := by
    rw [ι_eq_sum v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc]
  have h2 : ∑ j, θ j * (ExteriorAlgebra.ι ℂ v * contract j a)
      = -∑ j, ExteriorAlgebra.ι ℂ v * (θ j * contract j a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hanti, neg_mul, mul_assoc]
  rw [h1, h2, sub_neg_eq_add]

theorem degree_one : degree (1 : Grassmann J) = 0 := by
  simp [degree_apply, contract_one]

/-- The degree operator multiplies an ordered product of `k` vectors by `k`. -/
theorem degree_prod (l : List (J → ℂ)) :
    degree ((l.map (ExteriorAlgebra.ι ℂ)).prod)
      = (l.length : ℂ) • (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  induction l with
  | nil => simp [degree_one]
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [degree_ι_mul, ih, mul_smul_comm, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      add_comm]

omit [LinearOrder J] [Fintype J] in
/-- The dilation multiplies an ordered product of `k` vectors by `c ^ k`. -/
theorem dilate_prod (c : ℂ) (l : List (J → ℂ)) :
    dilate c ((l.map (ExteriorAlgebra.ι ℂ)).prod)
      = c ^ l.length • (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [map_mul, ih, dilate_ι, smul_mul_smul_comm, pow_succ']

omit [Fintype J] in
/-- A monomial is an ordered product of as many vectors as it has generators. -/
theorem monomial_eq_prod [Fintype J] (I : Finset J) :
    ∃ l : List (J → ℂ), l.length = I.card
      ∧ monomial I = (l.map (ExteriorAlgebra.ι ℂ)).prod := by
  have h := ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ J) (rfl : I.card = I.card)
  change _ = ExteriorAlgebra.ιMulti ℂ I.card _ at h
  rw [ExteriorAlgebra.ιMulti_apply] at h
  exact ⟨List.ofFn _, List.length_ofFn, by rw [List.map_ofFn]; exact h⟩

theorem degree_monomial (I : Finset J) : degree (monomial I) = (I.card : ℂ) • monomial I := by
  obtain ⟨l, hl, h⟩ := monomial_eq_prod I
  rw [h, degree_prod, hl]

theorem dilate_monomial (c : ℂ) (I : Finset J) :
    dilate c (monomial I) = c ^ I.card • monomial I := by
  obtain ⟨l, hl, h⟩ := monomial_eq_prod I
  rw [h, dilate_prod, hl]

/-- The coefficients of the image by a linear map which is diagonal on the monomials. -/
theorem coeff_of_diagonal (A : Grassmann J →ₗ[ℂ] Grassmann J) (lam : Finset J → ℂ)
    (hA : ∀ K, A (monomial K) = lam K • monomial K) (I : Finset J) (a : Grassmann J) :
    coeff I (A a) = lam I * coeff I a := by
  have h : (coeff I) ∘ₗ A = lam I • coeff I := monomial.ext fun K => by
    simp only [LinearMap.comp_apply, hA, map_smul, LinearMap.smul_apply, coeff,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hKI
    · rw [hKI]
    · simp
  exact LinearMap.congr_fun h a

theorem coeff_degree (I : Finset J) (a : Grassmann J) :
    coeff I (degree a) = (I.card : ℂ) * coeff I a :=
  coeff_of_diagonal degree _ degree_monomial I a

/-- A product of fewer one-forms than there are generators has no top component. -/
theorem coeff_univ_prod_ι_eq_zero (l : List (J → ℂ)) (hl : l.length < Fintype.card J) :
    coeff Finset.univ (l.map (ExteriorAlgebra.ι ℂ)).prod = 0 := by
  have h := coeff_degree Finset.univ (l.map (ExteriorAlgebra.ι ℂ)).prod
  rw [degree_prod, map_smul, smul_eq_mul, Finset.card_univ] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (by exact_mod_cast hl.ne)

theorem coeff_dilate (c : ℂ) (I : Finset J) (a : Grassmann J) :
    coeff I (dilate c a) = c ^ I.card * coeff I a :=
  coeff_of_diagonal (dilate c).toLinearMap _ (dilate_monomial c) I a

omit [LinearOrder J] [Fintype J] in
/-- A contraction after a dilation is the dilation after the contraction, times `c`. -/
theorem contract_dilate (c : ℂ) (j : J) (a : Grassmann J) :
    contract j (dilate c a) = c • dilate c (contract j a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : contract j (algebraMap ℂ (Grassmann J) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    rw [AlgHom.commutes, h1, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | ι_mul x v hx =>
    change contract j (dilate c (ExteriorAlgebra.ι ℂ v * x))
      = c • dilate c (contract j (ExteriorAlgebra.ι ℂ v * x))
    rw [map_mul, dilate_ι, smul_mul_assoc, map_smul, contract_ι_mul, hx, contract_ι_mul,
      map_sub, map_smul, map_mul, dilate_ι]
    simp only [mul_smul_comm, smul_mul_assoc]

omit [LinearOrder J] [Fintype J] in
/-- Berezin integration after a dilation: the dilation comes out with a power of `c`. -/
theorem berezin_dilate (c : ℂ) (l : List J) (a : Grassmann J) :
    berezin l (dilate c a) = c ^ l.length • dilate c (berezin l a) := by
  induction l generalizing a with
  | nil => simp [berezin]
  | cons i l ih =>
    simp only [berezin, LinearMap.comp_apply, List.length_cons]
    rw [contract_dilate, map_smul, ih, smul_smul, pow_succ']

/-- Contraction with the Euler vector field `∑ₑ tₑ ∂/∂tₑ` at the point `t`. -/
noncomputable def eulerContract (t : J → ℝ) : Grassmann J →ₗ[ℂ] Grassmann J :=
  ∑ e, ((t e : ℝ) : ℂ) • contract e

omit [LinearOrder J] in
theorem eulerContract_apply (t : J → ℝ) (a : Grassmann J) :
    eulerContract t a = ∑ e, ((t e : ℝ) : ℂ) • contract e a := by
  simp [eulerContract, LinearMap.sum_apply]

end Grassmann

/-- The coordinate frame of `J → ℝ`: the generator `e` goes with `∂/∂tₑ`. -/
def coordFrame (J : Type*) [DecidableEq J] : Frame (J → ℝ) J where
  re e := Pi.single e 1
  im _ := 0

namespace Form

variable {J : Type*} [LinearOrder J] [Fintype J]

omit [LinearOrder J] [Fintype J] in
theorem differentiableAt_coord (e : J) (t : J → ℝ) :
    DifferentiableAt ℝ (fun s : J → ℝ => ((s e : ℝ) : ℂ)) t :=
  (Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) e)).differentiableAt

/-- The derivative of a coordinate along a direction of the coordinate frame. -/
theorem coordFrame_deriv_coord (e f : J) (t : J → ℝ) :
    (coordFrame J).deriv f (fun s : J → ℝ => ((s e : ℝ) : ℂ)) t = if e = f then 1 else 0 := by
  have h : HasFDerivAt (fun s : J → ℝ => ((s e : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) e)) t :=
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) e)).hasFDerivAt
  rw [Frame.deriv_of_hasFDerivAt _ _ h]
  simp only [coordFrame, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Pi.zero_apply, Complex.ofRealCLM_apply, Complex.ofReal_zero, mul_zero,
    add_zero]
  split_ifs <;> simp

/-- The derivative along `f` of the identity `ι_E ω = 0`. -/
theorem contract_add_euler_deriv {U : Set (J → ℝ)} (hU : IsOpen U) {ω : Form (J → ℝ) J}
    (hdiff : ∀ t ∈ U, DiffAt ω t)
    (heuler : ∀ t ∈ U, Grassmann.eulerContract t (ω t) = 0) {t : J → ℝ} (ht : t ∈ U) (f : J) :
    Grassmann.contract f (ω t)
      + ∑ e, ((t e : ℝ) : ℂ)
          • Grassmann.contract e (mapCoeff ((coordFrame J).deriv f) ω t) = 0 := by
  have hX : (fun s => Grassmann.eulerContract s (ω s))
      =ᶠ[nhds t] fun _ => (0 : Grassmann J) := by
    filter_upwards [hU.mem_nhds ht] with s hs using heuler s hs
  have h0 : mapCoeff ((coordFrame J).deriv f) (fun s => Grassmann.eulerContract s (ω s)) t
      = 0 := by
    rw [mapCoeff_deriv_congr (coordFrame J) f hX, mapCoeff_deriv_const]
  set τ : J → Form (J → ℝ) J := fun e => ofFun (fun s' : J → ℝ => ((s' e : ℝ) : ℂ)) with hτ
  set κ : J → Form (J → ℝ) J := fun e s' => Grassmann.contract e (ω s') with hκ
  have hform : (fun s : J → ℝ => Grassmann.eulerContract s (ω s))
      = fun s => ∑ e ∈ Finset.univ, (τ e * κ e) s := by
    funext s
    simp only [Grassmann.eulerContract_apply, Pi.mul_apply, Algebra.smul_def]
    rfl
  have hterm : ∀ e, mapCoeff ((coordFrame J).deriv f) (τ e * κ e) t
      = (if e = f then (1 : ℂ) else 0) • Grassmann.contract e (ω t)
        + ((t e : ℝ) : ℂ)
          • Grassmann.contract e (mapCoeff ((coordFrame J).deriv f) ω t) := by
    intro e
    rw [mapCoeff_deriv_mul (coordFrame J) f (diffAt_ofFun (differentiableAt_coord e t))
      (diffAt_linear _ (hdiff t ht)), mapCoeff_deriv_ofFun (coordFrame J) f
      (differentiableAt_coord e t), mapCoeff_deriv_linear (coordFrame J) f _ (hdiff t ht),
      coordFrame_deriv_coord, smul_mul_assoc, one_mul]
    exact congrArg₂ (· + ·) rfl (Algebra.smul_def _ _).symm
  have hsum := mapCoeff_deriv_sum (coordFrame J) f Finset.univ (fun e => τ e * κ e) (x := t)
    (fun e _ => diffAt_mul (diffAt_ofFun (differentiableAt_coord e t))
      (diffAt_linear _ (hdiff t ht)))
  rw [hform] at h0
  have h0' : ∑ e, mapCoeff ((coordFrame J).deriv f) (τ e * κ e) t = 0 := hsum.symm.trans h0
  simp only [hterm, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h0'
  exact h0'

/-- For a closed form annihilated by the Euler vector field on an open set, the degree operator
plus the Euler derivative of the coefficients vanishes: the Lie derivative along the Euler
vector field, by Cartan's formula. -/
theorem degree_add_euler {U : Set (J → ℝ)} (hU : IsOpen U) {ω : Form (J → ℝ) J}
    (hdiff : ∀ t ∈ U, DiffAt ω t) (hclosed : ∀ t ∈ U, d (coordFrame J) ω t = 0)
    (heuler : ∀ t ∈ U, Grassmann.eulerContract t (ω t) = 0) {t : J → ℝ} (ht : t ∈ U) :
    Grassmann.degree (ω t)
      + ∑ e, ((t e : ℝ) : ℂ) • mapCoeff ((coordFrame J).deriv e) ω t = 0 := by
  -- from closedness
  have hc : ∀ e, mapCoeff ((coordFrame J).deriv e) ω t
      = ∑ f, Grassmann.θ f
          * Grassmann.contract e (mapCoeff ((coordFrame J).deriv f) ω t) := by
    intro e
    have h := congrArg (Grassmann.contract e) (hclosed t ht)
    simp only [d, dOn, map_sum, Grassmann.contract_θ_mul, map_zero, Finset.sum_sub_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact sub_eq_zero.mp h
  have hs : ∑ f, Grassmann.θ f * (Grassmann.contract f (ω t)
      + ∑ e, ((t e : ℝ) : ℂ)
          • Grassmann.contract e (mapCoeff ((coordFrame J).deriv f) ω t)) = 0 :=
    Finset.sum_eq_zero fun f _ => by
      rw [contract_add_euler_deriv hU hdiff heuler ht f, mul_zero]
  have h2 : ∑ e, ((t e : ℝ) : ℂ) • mapCoeff ((coordFrame J).deriv e) ω t
      = ∑ f, ∑ e, ((t e : ℝ) : ℂ)
          • (Grassmann.θ f
            * Grassmann.contract e (mapCoeff ((coordFrame J).deriv f) ω t)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    conv_lhs => rw [hc e]
    rw [Finset.smul_sum]
  rw [h2, Grassmann.degree_apply, ← Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum, mul_smul_comm] at hs
  exact hs

/-- **A closed form annihilated by the Euler vector field is invariant under dilations.** On an
open cone `U` of `J → ℝ`, let `ω` have differentiable coefficients, be closed, and be
annihilated by contraction with `∑ₑ tₑ ∂/∂tₑ`. Then the pullback of `ω` by the dilation
`t ↦ c t` is `ω`, for every `c > 0`. -/
theorem dilate_eq {U : Set (J → ℝ)} (hU : IsOpen U)
    (hcone : ∀ t ∈ U, ∀ c : ℝ, 0 < c → c • t ∈ U) {ω : Form (J → ℝ) J}
    (hdiff : ∀ t ∈ U, DiffAt ω t) (hclosed : ∀ t ∈ U, d (coordFrame J) ω t = 0)
    (heuler : ∀ t ∈ U, Grassmann.eulerContract t (ω t) = 0) {t : J → ℝ} (ht : t ∈ U) {c : ℝ}
    (hc : 0 < c) : Grassmann.dilate (c : ℂ) (ω (c • t)) = ω t := by
  refine Grassmann.monomial.ext_elem fun I => ?_
  change Grassmann.coeff I (Grassmann.dilate (c : ℂ) (ω (c • t))) = Grassmann.coeff I (ω t)
  rw [Grassmann.coeff_dilate]
  -- the equation of the coefficient
  have hH : ∀ s ∈ U, (I.card : ℂ) * coeff I ω s + fderiv ℝ (coeff I ω) s s = 0 := by
    intro s hs
    have h := congrArg (Grassmann.coeff I) (degree_add_euler hU hdiff hclosed heuler hs)
    rw [map_add, Grassmann.coeff_degree, map_sum, map_zero] at h
    have h2 : ∀ e, Grassmann.coeff I (((s e : ℝ) : ℂ) • mapCoeff ((coordFrame J).deriv e) ω s)
        = s e • fderiv ℝ (coeff I ω) s (Pi.single e 1) := by
      intro e
      have h3 : Grassmann.coeff I (mapCoeff ((coordFrame J).deriv e) ω s)
          = (coordFrame J).deriv e (coeff I ω) s := congrFun (coeff_ofCoeff _ I) s
      rw [map_smul, h3, Complex.real_smul]
      simp [Frame.deriv, coordFrame]
    have hsum : s = ∑ e, s e • (Pi.single e 1 : J → ℝ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    have h4 : fderiv ℝ (coeff I ω) s s
        = ∑ e, s e • fderiv ℝ (coeff I ω) s (Pi.single e 1) := by
      calc fderiv ℝ (coeff I ω) s s
          = fderiv ℝ (coeff I ω) s (∑ e, s e • (Pi.single e 1 : J → ℝ)) :=
            congrArg _ hsum
        _ = ∑ e, s e • fderiv ℝ (coeff I ω) s (Pi.single e 1) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun e _ => map_smul _ _ _
    simp only [h2] at h
    rw [h4]
    exact h
  -- the function of the dilation parameter has vanishing derivative
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ I.card * coeff I ω (x • t) with hg
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x := by
    intro x hx
    have hs := hcone t ht x hx
    have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) ((1 : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ I.card)
        ((I.card : ℂ) * (x : ℂ) ^ (I.card - 1) * ((1 : ℝ) : ℂ)) x := h0.pow I.card
    have hsm : HasDerivAt (fun y : ℝ => y • t) t x := by
      simpa using (hasDerivAt_id x).smul_const t
    have h2 : HasDerivAt (fun y : ℝ => coeff I ω (y • t))
        (fderiv ℝ (coeff I ω) (x • t) t) x :=
      HasFDerivAt.comp_hasDerivAt (l := coeff I ω) (l' := fderiv ℝ (coeff I ω) (x • t)) x
        (hdiff _ hs I).hasFDerivAt hsm
    refine (h1.mul h2).congr_deriv ?_
    have hH' := hH _ hs
    rw [map_smul, Complex.real_smul] at hH'
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    simp only [Complex.ofReal_one, mul_one]
    rcases Nat.eq_zero_or_pos I.card with hn | hn
    · rw [hn] at hH' ⊢
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul] at hH' ⊢
      exact (mul_eq_zero.mp hH').resolve_left hx0
    · have hpow : (x : ℂ) ^ I.card = (x : ℂ) ^ (I.card - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hpow]
      linear_combination (x : ℂ) ^ (I.card - 1) * hH'
  have hconst : g c = g 1 :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hderiv x hx).deriv) hc one_pos
  simpa [hg, coeff] using hconst

end Form

end HTProof

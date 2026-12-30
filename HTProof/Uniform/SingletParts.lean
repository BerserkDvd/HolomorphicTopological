module

public import HTProof.Uniform.SingletCouplings
public import HTProof.Uniform.SingletExpansion

/-!
# The sum over the genus, the words, the singlets and the closed index lines

Layer F, for statements M3 and M8 of `SPEC.md`, section 8. A polynomial in `ħ²` and the `ν_a` is the finite sum of
its monomials `ħ^(2g) ∏ ν_a^(h_a)` (`monomialExpansion`). So a function of the number `m` of the words, singlets
included, and of the number `n` of the singlets has the parts `singletPart g b n h`, the coefficient of
`ħ^(2g) ∏ ν_a^(h_a)` for `b = m - n` words in the other letters and `n` singlets.

* `SortedSinglets o y` lists what holds for the sums over the graphs (`TraceFamily.Singlet.sorted`): the singlets are
  among the words, there is at least one word, and the coefficient of a single singlet has no constant term.
* `singletTotal_eq_finsum`: under this condition the sum over the numbers of words and singlets of the values is the sum
  over `g`, `b`, `n` and `h` of `κ^(4g + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a)` times the parts. No exponent is negative.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Strings.Lines (sizes)
open scoped Classical

variable {A R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Monomials -/

namespace Coeff

/-- **The coefficients of the monomials** in `ħ²` and the `ν_a`. -/
def monomials : Coeff A R ≃ₗ[ℂ] ((Option A →₀ ℕ) →₀ R) :=
  TensorProduct.congr (MvPolynomial.basisMonomials (Option A) ℂ).repr (LinearEquiv.refl ℂ R) ≪≫ₗ
    TensorProduct.finsuppScalarLeft ℂ R (Option A →₀ ℕ)

theorem monomials_tmul (f : MvPolynomial (Option A) ℂ) (r : R) (d : Option A →₀ ℕ) :
    monomials (f ⊗ₜ[ℂ] r) d = f.coeff d • r := by
  rw [monomials, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact TensorProduct.finsuppScalarLeft_apply_tmul_apply (R := ℂ) (N := R) _ r d

/-- A polynomial at `ν_o = 1` has no monomial with `ν_o`. -/
theorem monomials_atOne (o : A) (c : Coeff A R) {d : Option A →₀ ℕ} (hd : d (some o) ≠ 0) :
    monomials (atOne o c) d = 0 := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy, add_zero]
  | tmul f r =>
    rw [atOne_tmul, monomials_tmul]
    refine smul_eq_zero_of_left ?_ r
    -- the variable `ν_o` does not occur
    let u : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ :=
      MvPolynomial.aeval fun v => if v = some o then 1 else MvPolynomial.X v
    have h1 : u f ∈ MvPolynomial.supported ℂ {v : Option A | v ≠ some o} := by
      induction f using MvPolynomial.induction_on with
      | C z =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ z
      | add f g hf hg => rw [map_add]; exact add_mem hf hg
      | mul_X f v hf =>
        rw [map_mul]
        refine mul_mem hf ?_
        rw [MvPolynomial.aeval_X]
        split_ifs with hv
        · exact one_mem _
        · exact MvPolynomial.X_mem_supported.mpr hv
    by_contra h2
    have h3 : some o ∈ (u f).vars := (MvPolynomial.mem_vars_iff_mem_support _).mpr
      ⟨d, MvPolynomial.mem_support_iff.mpr h2, Finsupp.mem_support_iff.mpr hd⟩
    exact MvPolynomial.mem_supported.mp h1 (Finset.mem_coe.mpr h3) rfl

theorem monomials_zero (c : Coeff A R) : monomials c 0 = constant c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
  | tmul f r =>
    rw [monomials_tmul, constant_tmul, MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq]
    rfl

theorem monomials_mapBy (u : R →ₗ[ℂ] S) (c : Coeff A R) (d : Option A →₀ ℕ) :
    monomials (mapBy u c) d = u (monomials c d) := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul f r => rw [mapBy_tmul, monomials_tmul, monomials_tmul, map_smul]

/-- The coefficient of a monomial, as a linear map. -/
def monomialPart (d : Option A →₀ ℕ) : Coeff A R →ₗ[ℂ] R := (Finsupp.lapply d).comp monomials.toLinearMap

end Coeff

/-- The expansion in the monomials with coefficients in `V`. -/
def monomialExpansion : V ⊗[ℂ] Coeff A R ≃ₗ[ℂ] ((Option A →₀ ℕ) →₀ V ⊗[ℂ] R) :=
  TensorProduct.congr (LinearEquiv.refl ℂ V) Coeff.monomials ≪≫ₗ TensorProduct.finsuppRight ℂ ℂ V R _

theorem monomialExpansion_apply (z : V ⊗[ℂ] Coeff A R) (d : Option A →₀ ℕ) :
    monomialExpansion z d = (Coeff.monomialPart d).lTensor V z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
  | tmul v c =>
    rw [monomialExpansion, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    exact TensorProduct.finsuppRight_apply_tmul_apply _ _ _

/-- **A linear function of the coefficients is the sum over the monomials.** -/
theorem lTensor_eq_sum {M : Type} [AddCommGroup M] [Module ℂ M] (u : Coeff A R →ₗ[ℂ] M) (z : V ⊗[ℂ] Coeff A R) :
    u.lTensor V z = (monomialExpansion z).sum fun d y =>
      (u.comp (TensorProduct.mk ℂ (MvPolynomial (Option A) ℂ) R (MvPolynomial.monomial d 1))).lTensor V y := by
  refine LinearMap.congr_fun (f := u.lTensor V) (g := (Finsupp.lsum ℂ fun d => (u.comp (TensorProduct.mk ℂ
    (MvPolynomial (Option A) ℂ) R (MvPolynomial.monomial d 1))).lTensor V).comp monomialExpansion.toLinearMap)
      (TensorProduct.ext' fun v c => ?_) z
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  | tmul f r =>
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => rw [add_tmul, tmul_add, map_add, map_add, hf, hg]
    | monomial d w =>
      have h1 : monomialExpansion (v ⊗ₜ[ℂ] (MvPolynomial.monomial d w ⊗ₜ[ℂ] r : Coeff A R)) =
          Finsupp.single d (v ⊗ₜ[ℂ] (w • r)) := Finsupp.ext fun d' => by
        rw [monomialExpansion_apply, LinearMap.lTensor_tmul]
        change v ⊗ₜ[ℂ] Coeff.monomials (MvPolynomial.monomial d w ⊗ₜ[ℂ] r) d' = _
        rw [Coeff.monomials_tmul, MvPolynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs
        · rfl
        · rw [zero_smul, tmul_zero]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Finsupp.lsum_single, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply, ← smul_tmul, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]

/-! ## The parts -/

/-- **The coefficient of `ħ^(2g) ∏ ν_a^(h_a)` for `b` closed words and `n` singlets** in a function of the numbers of
words and singlets. The number of words with the singlets is `b + n`. -/
def singletPart (g b n : ℕ) (h : A →₀ ℕ) : (ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] V ⊗[ℂ] R :=
  ((Coeff.monomialPart (h.optionElim g)).lTensor V).comp (Finsupp.lapply (b + n, n))

theorem singletPart_apply (g b n : ℕ) (h : A →₀ ℕ) (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) :
    singletPart g b n h y = (Coeff.monomialPart (h.optionElim g)).lTensor V (y (b + n, n)) := rfl

/-- The factor `κ^(4g + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a)` of a part. -/
def singletFactor (κ : R) (N : A → ℕ) (g b n : ℕ) (h : A →₀ ℕ) : R :=
  κ ^ (4 * g + 2 * b + 2 * (h.sum fun _ k => k) + n - 2) * (h.prod fun a k => N a ^ k : ℕ)

/-- **What holds for the sums over graphs** as functions of the numbers `m` of words and `n` of singlets, at
`ν_o = 1`: the singlets are among the words, there is at least one word, and for a single singlet the constant term is
zero. -/
structure SortedSinglets (o : A) (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) : Prop where
  le : ∀ x, y x ≠ 0 → x.2 ≤ x.1 ∧ 0 < x.1
  constant : (Coeff.constant (A := A) (R := R)).toLinearMap.lTensor V (y (1, 1)) = 0
  atOne : ∀ x, (Coeff.atOne o).toLinearMap.lTensor V (y x) = y x

variable {o : A} {y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R}

/-- The part of a single singlet without a power of `ħ²` or of the `ν_a` is zero. -/
theorem SortedSinglets.singletPart_single (hy : SortedSinglets o y) : singletPart 0 0 1 0 y = 0 := by
  refine Eq.trans ?_ hy.constant
  rw [singletPart_apply]
  refine congrArg (fun u : Coeff A R →ₗ[ℂ] R => u.lTensor V (y (1, 1))) (LinearMap.ext fun c => ?_)
  have h : (0 : A →₀ ℕ).optionElim 0 = 0 := Finsupp.ext fun a => by cases a <;> simp
  rw [h]
  exact Coeff.monomials_zero c

/-- There is no part without words and singlets. -/
theorem SortedSinglets.singletPart_empty (hy : SortedSinglets o y) (g : ℕ) (h : A →₀ ℕ) :
    singletPart g 0 0 h y = 0 := by
  rw [singletPart_apply, not_not.mp fun h0 => (hy.le (0 + 0, 0) h0).2.ne' rfl, map_zero]

/-- There is no part with `ν_o`. -/
theorem SortedSinglets.singletPart_single_index (hy : SortedSinglets o y) (g b n : ℕ) {h : A →₀ ℕ} (ho : h o ≠ 0) :
    singletPart g b n h y = 0 := by
  rw [singletPart_apply, ← hy.atOne, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have h1 : (Coeff.monomialPart (h.optionElim g)).comp (Coeff.atOne (R := R) o).toLinearMap = 0 :=
    LinearMap.ext fun c => Coeff.monomials_atOne o c (by rwa [Finsupp.optionElim_apply_some])
  rw [h1, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Only finitely many parts are not zero. -/
theorem finite_singletPart (y : ℕ × ℕ →₀ V ⊗[ℂ] Coeff A R) :
    {x : ℕ × ℕ × ℕ × (A →₀ ℕ) | singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y ≠ 0}.Finite := by
  let u (x : ℕ × ℕ × ℕ × (A →₀ ℕ)) : Σ _ : ℕ × ℕ, Option A →₀ ℕ := ⟨(x.2.1 + x.2.2.1, x.2.2.1), x.2.2.2.optionElim x.1⟩
  have hu : Function.Injective u := fun x x' h => by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨h3, h4⟩ := Prod.mk_inj.mp h1
    have h5 := eq_of_heq h2
    have h6 := congrArg (fun d => d none) h5
    have h7 := congrArg Finsupp.some h5
    simp only [Finsupp.optionElim_apply_none, Finsupp.some_optionElim] at h6 h7
    exact Prod.ext h6 (Prod.ext (by omega) (Prod.ext h4 h7))
  refine Set.Finite.subset (Set.Finite.preimage hu.injOn
    (y.support.sigma fun x => (monomialExpansion (y x)).support).finite_toSet) fun x hx => ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_sigma, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
    monomialExpansion_apply]
  exact ⟨fun h => hx (by rw [singletPart_apply, h, map_zero]), hx⟩

/-- The value of a monomial. -/
theorem singletWeight_monomial' (κ : Subalgebra.center ℂ R) (N : A → ℕ) {m n : ℕ} {d : Option A →₀ ℕ} (h1 : n ≤ m)
    (h2 : d.some o = 0) (h3 : 2 ≤ 4 * d none + 2 * (d.some.sum fun _ k => k) + (2 * m - n)) (r : R) :
    singletWeight κ N o (2 * m - n) (MvPolynomial.monomial d 1 ⊗ₜ[ℂ] r) =
      singletFactor (κ : R) N (d none) (m - n) n d.some * r := by
  have h4 : (MvPolynomial.monomial d 1 : MvPolynomial (Option A) ℂ) = MvPolynomial.X none ^ d none *
      d.some.prod fun a k => MvPolynomial.X (some a) ^ k := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    exact Finsupp.prod_option_index d _ (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  have h5 : 4 * d none + 2 * (d.some.sum fun _ k => k) + (2 * m - n) - 2 =
      4 * d none + 2 * (m - n) + 2 * (d.some.sum fun _ k => k) + n - 2 := by omega
  rw [h4, singletWeight_monomial _ _ _ h2 r h3, h5, singletFactor, mul_assoc]

/-- **The sum over `g`, `b`, `n` and `h`.** The sum over the numbers of words and singlets of the values is the finite
sum over the genus `g`, the number `b` of closed words, the number `n` of singlets and the numbers `h_a` of closed
index lines of the factor `κ^(4g + 2b + 2∑h_a + n - 2) ∏ N_a^(h_a)` times the parts. -/
theorem singletTotal_eq_finsum (hy : SortedSinglets o y) (κ : Subalgebra.center ℂ R) (N : A → ℕ) :
    singletTotal o κ N y = ∑ᶠ x : ℕ × ℕ × ℕ × (A →₀ ℕ), (LinearMap.mulLeft ℂ
      (singletFactor (κ : R) N x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor V (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y) := by
  let F (x : ℕ × ℕ × ℕ × (A →₀ ℕ)) : V ⊗[ℂ] R := (LinearMap.mulLeft ℂ
    (singletFactor (κ : R) N x.1 x.2.1 x.2.2.1 x.2.2.2)).lTensor V (singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y)
  let E (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) : V ⊗[ℂ] R := ((singletWeight κ N o (2 * z.1.1 - z.1.2)).comp
    (TensorProduct.mk ℂ (MvPolynomial (Option A) ℂ) R (MvPolynomial.monomial z.2 1))).lTensor V
      (monomialExpansion (y z.1) z.2)
  let i (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) : ℕ × ℕ × ℕ × (A →₀ ℕ) := (z.2 none, z.1.1 - z.1.2, z.1.2, z.2.some)
  have hi (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) (h : z.1.2 ≤ z.1.1) :
      singletPart (i z).1 (i z).2.1 (i z).2.2.1 (i z).2.2.2 y = monomialExpansion (y z.1) z.2 := by
    change singletPart (z.2 none) (z.1.1 - z.1.2) z.1.2 z.2.some y = _
    rw [singletPart_apply, Finsupp.optionElim_some, Nat.sub_add_cancel h, monomialExpansion_apply]
  -- the conditions on a monomial which occurs
  have h1 (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) (h : monomialExpansion (y z.1) z.2 ≠ 0) : z.1.2 ≤ z.1.1 ∧
      z.2.some o = 0 ∧ 2 ≤ 4 * z.2 none + 2 * (z.2.some.sum fun _ k => k) + (2 * z.1.1 - z.1.2) := by
    have h2 : y z.1 ≠ 0 := fun h3 => h (by rw [h3, map_zero, Finsupp.zero_apply])
    obtain ⟨h3, h4⟩ := hy.le z.1 h2
    refine ⟨h3, ?_, ?_⟩
    · by_contra h7
      exact h ((hi z h3).symm.trans (hy.singletPart_single_index _ _ _ h7))
    · by_contra h7
      have h8 : z.1.1 = 1 ∧ z.1.2 = 1 ∧ z.2 none = 0 ∧ (z.2.some.sum fun _ k => k) = 0 := by omega
      obtain ⟨h9, h10, h11, h12⟩ := h8
      have h13 : z.2.some = 0 := by
        refine Finsupp.ext fun a => ?_
        by_contra h14
        exact h14 (Finset.sum_eq_zero_iff.mp h12 a (Finsupp.mem_support_iff.mpr h14))
      refine h ((hi z h3).symm.trans ?_)
      have h14 : i z = (0, 0, 1, 0) := by
        change (z.2 none, z.1.1 - z.1.2, z.1.2, z.2.some) = _
        rw [h9, h10, h11, h13]
      rw [h14]
      exact hy.singletPart_single
  have h2 (z : Σ _ : ℕ × ℕ, Option A →₀ ℕ) (h : monomialExpansion (y z.1) z.2 ≠ 0) : E z = F (i z) := by
    obtain ⟨h3, h4, h5⟩ := h1 z h
    change _ = LinearMap.lTensor V _ (singletPart (i z).1 (i z).2.1 (i z).2.2.1 (i z).2.2.2 y)
    rw [hi z h3]
    exact congrArg (fun u : R →ₗ[ℂ] R => u.lTensor V (monomialExpansion (y z.1) z.2))
      (LinearMap.ext fun r => singletWeight_monomial' κ N h3 h4 h5 r)
  -- the two sums
  have h3 : singletTotal o κ N y = ∑ z ∈ y.support.sigma fun x => (monomialExpansion (y x)).support, E z := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun x _ => lTensor_eq_sum _ (y x)
  rw [h3, finsum_eq_sum_of_support_subset (s := (finite_singletPart y).toFinset) F fun x hx =>
    Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr fun h => hx (by
      change LinearMap.lTensor V _ _ = 0
      rw [h, map_zero]))]
  have h4 {z : Σ _ : ℕ × ℕ, Option A →₀ ℕ} (hz : z ∈ y.support.sigma fun x => (monomialExpansion (y x)).support) :
      monomialExpansion (y z.1) z.2 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hz).2
  refine Finset.sum_bij (fun z _ => i z) (fun z hz => ?_) (fun z hz z' hz' h => ?_) (fun x hx => ?_)
    fun z hz => h2 z (h4 hz)
  · refine (Set.Finite.mem_toFinset _).mpr ?_
    change singletPart (i z).1 (i z).2.1 (i z).2.2.1 (i z).2.2.2 y ≠ 0
    rw [hi z (h1 z (h4 hz)).1]
    exact h4 hz
  · have h5 := (h1 z (h4 hz)).1
    have h5' := (h1 z' (h4 hz')).1
    obtain ⟨h6, h7⟩ := Prod.mk_inj.mp h
    obtain ⟨h8, h9⟩ := Prod.mk_inj.mp h7
    obtain ⟨h10, h11⟩ := Prod.mk_inj.mp h9
    have h12 : z.2 = z'.2 := by rw [← Finsupp.optionElim_some z.2, h6, h11, Finsupp.optionElim_some]
    exact Sigma.ext (Prod.ext (by omega) h10) (heq_of_eq h12)
  · have h5 : singletPart x.1 x.2.1 x.2.2.1 x.2.2.2 y ≠ 0 := (Set.Finite.mem_toFinset _).mp hx
    rw [singletPart_apply, ← monomialExpansion_apply] at h5
    refine ⟨⟨(x.2.1 + x.2.2.1, x.2.2.1), x.2.2.2.optionElim x.1⟩, Finset.mem_sigma.mpr
      ⟨Finsupp.mem_support_iff.mpr fun h6 => h5 (by rw [h6, map_zero, Finsupp.zero_apply]),
        Finsupp.mem_support_iff.mpr h5⟩, ?_⟩
    exact Prod.ext (Finsupp.optionElim_apply_none _ _) (Prod.ext (Nat.add_sub_cancel _ _)
      (Prod.ext rfl (Finsupp.some_optionElim _ _)))

end HTProof.Uniform
end

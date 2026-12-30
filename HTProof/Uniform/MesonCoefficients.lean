module

public import HTProof.Uniform.SingletWeights
public import HTProof.Uniform.SpecialValues

/-!
# The variable `ħ` for couplings with mesons

Layer F, for statement M9 of `SPEC.md`, section 8. Let `f` be a type of which there is exactly one index. Then the
empty word `ν_f` has the value `ħ`. So for couplings with mesons the coefficients are polynomials in `ħ`, and not only
in `ħ²`, and in the `ν_a` for `a ≠ f`. They are elements of the same algebra `Coeff A R`, in which now the variable with
the index `none` stands for `ħ`, and in which `ν_f` does not occur, that is, `Coeff.atOne f c = c`.

* `Coeff.fold f` replaces `ħ²` by the square of the variable `ħ`, and `ν_f` by `ħ`. Conversely `Coeff.unfold f` replaces
  the variable `ħ` by `ν_f`. On polynomials without `ν_f` first `unfold` and then `fold` is the identity
  (`fold_unfold`).
* `Coeff.loopValue f P N` is the value of such a coefficient: the variable `ħ` has the value `ħ`, and `ν_a` the value
  `ħ N_a`. It is the value of the unfolded coefficient for one index of the type `f`. By `loopValue_fold` the folded
  coefficient has the same value as the given one, if there is one index of the type `f`.
* `Coeff.eq_zero_of_loopValues`: these values, for complex `ħ ≠ 0`, determine a coefficient without `ν_f`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Pairing Pairing.Koszul MvPolynomial TensorProduct
open scoped Classical

variable {A R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

namespace Coeff

/-! ## The two substitutions -/

/-- The substitution `ħ² ↦ ħ·ħ`, `ν_f ↦ ħ`. The variable `none` is `ħ²` before and `ħ` after it. -/
def folding (f : A) : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ :=
  aeval fun v => v.elim (X none ^ 2) fun a => if a = f then X none else X (some a)

/-- The substitution `ħ ↦ ν_f`. -/
def unfolding (f : A) : MvPolynomial (Option A) ℂ →ₐ[ℂ] MvPolynomial (Option A) ℂ :=
  aeval fun v => v.elim (X (some f)) fun a => X (some a)

/-- **The coefficient written with the variable `ħ`**: `ħ²` is replaced by `ħ·ħ` and `ν_f` by `ħ`. -/
abbrev fold (f : A) : Coeff A R →ₐ[ℂ] Coeff A R := specialize (folding f)

/-- **The coefficient written with `ν_f`** in place of the variable `ħ`. -/
abbrev unfold (f : A) : Coeff A R →ₐ[ℂ] Coeff A R := specialize (unfolding f)

/-- The power `ħ^n` of the variable `ħ`. -/
def loop (n : ℕ) : Coeff A R := (X none ^ n : MvPolynomial (Option A) ℂ) ⊗ₜ[ℂ] 1

theorem loop_mul (m n : ℕ) : loop (A := A) (R := R) m * loop n = loop (m + n) := by
  rw [loop, loop, loop, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_add]

theorem loop_zero : loop (A := A) (R := R) 0 = 1 := by rw [loop, pow_zero, Algebra.TensorProduct.one_def]

theorem commute_loop (n : ℕ) (c : Coeff A R) : Commute (loop n) c := commute_poly _ c

theorem oneAt_folding (f : A) (g : MvPolynomial (Option A) ℂ) : oneAt f (folding f g) = folding f g := by
  have h : (oneAt f).comp (folding f) = folding f := algHom_ext fun v => by
    rw [AlgHom.comp_apply, folding, aeval_X]
    cases v with
    | none => rw [Option.elim_none, map_pow, aeval_X, ite_eq_right (by simp)]
    | some a =>
      rw [Option.elim_some]
      split_ifs with ha
      · rw [aeval_X, ite_eq_right (by simp)]
      · rw [aeval_X, ite_eq_right fun h => ha (Option.some_injective _ h)]
  exact DFunLike.congr_fun h g

/-- The folded coefficient does not contain `ν_f`. -/
theorem atOne_fold (f : A) (c : Coeff A R) : atOne f (fold f c) = fold f c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g r => rw [specialize_tmul, atOne_tmul, oneAt_folding]

theorem atOne_loop (f : A) (n : ℕ) : atOne f (loop (R := R) n) = loop n := by
  rw [loop, atOne_tmul, map_pow, aeval_X, ite_eq_right (by simp)]

theorem fold_atOne (f : A) (c : Coeff A R) : fold f (unfold f (atOne f c)) = atOne f c := by
  have h : ((folding f).comp (unfolding f)).comp (oneAt f) = oneAt f := algHom_ext fun v => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    split_ifs with hv
    · rw [map_one, map_one]
    · cases v with
      | none => rw [unfolding, aeval_X, Option.elim_none, folding, aeval_X, Option.elim_some, ite_eq_left rfl]
      | some a =>
        rw [unfolding, aeval_X, Option.elim_some, folding, aeval_X, Option.elim_some,
          ite_eq_right fun h => hv (congrArg some h)]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g r =>
    rw [atOne_tmul, specialize_tmul, specialize_tmul]
    exact congrArg (· ⊗ₜ[ℂ] r) (DFunLike.congr_fun h g)

/-- **On coefficients without `ν_f`** first unfolding and then folding is the identity. -/
theorem fold_unfold {f : A} {c : Coeff A R} (hc : atOne f c = c) : fold f (unfold f c) = c := by
  rw [← hc, fold_atOne]

/-! ## Values -/

variable (f : A) (P : Parameters R) (N : A → ℕ)

/-- **The value of a coefficient with the variable `ħ`**: the variable has the value `ħ`, and `ν_a` the value `ħ N_a`
for `a ≠ f`. -/
def loopValue : Coeff A R →ₐ[ℂ] R := (value P (Function.update N f 1)).comp (unfold f)

variable {f N}

/-- **Folding does not change the values**, if there is one index of the type `f`. -/
theorem loopValue_fold (hN : N f = 1) (c : Coeff A R) : loopValue f P N (fold f c) = value P N c := by
  have h0 : Function.update N f 1 = N := by rw [← hN, Function.update_eq_self]
  rw [loopValue, h0]
  have h : (aeval (point P N)).comp ((unfolding f).comp (folding f)) = aeval (point P N) := algHom_ext fun v => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, folding, aeval_X]
    have h1 : point P N (some f) = point P N none ^ 0 *
        ⟨P.hbar, Subalgebra.mem_center_iff.mpr fun x => (P.central x).eq.symm⟩ := by
      rw [pow_zero, one_mul]
      change (N f : Subalgebra.center ℂ R) * _ = _
      rw [hN, Nat.cast_one, one_mul]
    cases v with
    | none =>
      rw [Option.elim_none, map_pow, map_pow, unfolding, aeval_X, Option.elim_none, aeval_X, aeval_X, h1, pow_zero,
        one_mul]
      rfl
    | some a =>
      rw [Option.elim_some]
      split_ifs with ha
      · rw [unfolding, aeval_X, Option.elim_none, aeval_X, aeval_X, ha]
      · rw [unfolding, aeval_X, Option.elim_some]
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul g r =>
    rw [AlgHom.comp_apply, specialize_tmul, specialize_tmul, value_tmul, value_tmul]
    exact congrArg (fun y : Subalgebra.center ℂ R => (y : R) * r) (DFunLike.congr_fun h g)

theorem loopValue_loop (n : ℕ) (c : Coeff A R) : loopValue f P N (loop n * c) = P.hbar ^ n * loopValue f P N c := by
  rw [map_mul]
  refine congrArg (· * _) ?_
  rw [loopValue, AlgHom.comp_apply, loop, specialize_tmul, map_pow, unfolding, aeval_X, Option.elim_none,
    value_tmul, map_pow, aeval_X, mul_one]
  have h : point P (Function.update N f 1) (some f) =
      ⟨P.hbar, Subalgebra.mem_center_iff.mpr fun x => (P.central x).eq.symm⟩ := by
    change (Function.update N f 1 f : Subalgebra.center ℂ R) * _ = _
    rw [Function.update_self, Nat.cast_one, one_mul]
  rw [h]
  rfl

/-- **The value of a monomial**: `ħ^k ∏ ν_a^(h_a) r` with `h_f = 0` has the value `ħ^k ∏ (ħ N_a)^(h_a) r`. -/
theorem loopValue_monomial (k : ℕ) (h : A →₀ ℕ) (h0 : h f = 0) (r : R) :
    loopValue f P N ((X none ^ k * h.prod fun a n => X (some a) ^ n : MvPolynomial (Option A) ℂ) ⊗ₜ[ℂ] r) =
      P.hbar ^ (k + h.sum fun _ n => n) * ((h.prod fun a n => N a ^ n : ℕ) * r) := by
  have h1 : (X none ^ k * h.prod fun a n => X (some a) ^ n : MvPolynomial (Option A) ℂ) ⊗ₜ[ℂ] r =
      loop k * ((h.prod fun a n => X (some a) ^ n : MvPolynomial (Option A) ℂ) ⊗ₜ[ℂ] r) := by
    rw [loop, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  let z : Subalgebra.center ℂ R := ⟨P.hbar, Subalgebra.mem_center_iff.mpr fun x => (P.central x).eq.symm⟩
  have h2 : (aeval (point P (Function.update N f 1))) (unfolding f
      (h.prod fun a n => X (some a) ^ n : MvPolynomial (Option A) ℂ)) =
        z ^ (h.sum fun _ n => n) * (h.prod fun a n => N a ^ n : ℕ) := by
    rw [Finsupp.prod, map_prod, map_prod, Finsupp.sum, Finsupp.prod, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have h3 : a ≠ f := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp ha h0
    rw [map_pow, map_pow, unfolding, aeval_X, Option.elim_some, aeval_X]
    change ((Function.update N f 1 a : ℕ) * z) ^ h a = _
    rw [Function.update_of_ne h3, mul_pow, Nat.cast_pow, mul_comm]
  rw [h1, loopValue_loop, loopValue, AlgHom.comp_apply, specialize_tmul, value_tmul, h2, pow_add, mul_assoc,
    Subalgebra.coe_mul, mul_assoc]
  exact congrArg (fun y => _ * (P.hbar ^ _ * (y * r))) (map_natCast (Subalgebra.center ℂ R).val _)

theorem loopValue_parity (c : Coeff A R) : P.parity (loopValue f P N c) = loopValue f P N (parity A P c) := by
  rw [loopValue, AlgHom.comp_apply, value_parity, parity_specialize]
  rfl

theorem loopValue_mem {c : Coeff A R} (hc : c ∈ ideal A P) : loopValue f P N c ∈ P.ideal :=
  value_mem P _ (specialize_mem_ideal _ P hc)

theorem parity_loop (n : ℕ) : parity A P (loop n) = loop n := by rw [loop, parity_tmul, map_one]

variable {P} in
theorem loopValue_mapBy {P' : Parameters S} {u : R →ₗ[ℂ] S} (hu : ∀ r, u (P.hbar * r) = P'.hbar * u r)
    (c : Coeff A R) : loopValue f P' N (mapBy u c) = u (loopValue f P N c) := by
  rw [loopValue, AlgHom.comp_apply, specialize_mapBy, value_mapBy hu]
  rfl

theorem mapBy_loop (u : R →ₗ[ℂ] S) (n : ℕ) (c : Coeff A R) : mapBy u (loop n * c) = loop n * mapBy u c := by
  induction c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul g r => rw [loop, loop, Algebra.TensorProduct.tmul_mul_tmul, mapBy_tmul, mapBy_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]

/-! ## The values determine the coefficient -/

/-- A polynomial in `ħ` and the `ν_a` is zero if its values at `ħ` and `ħ N_a` are zero for all complex `ħ ≠ 0` and all
large integers `N_a`. Only finitely many of the integers have to be changed. -/
theorem loop_eq_zero (n : A → ℕ) (g : MvPolynomial (Option A) ℂ)
    (h : ∀ (ħ : ℂ) (N : A → ℕ), ħ ≠ 0 → (∀ a, n a ≤ N a) → {a | N a ≠ n a}.Finite →
      MvPolynomial.eval (fun v => v.elim ħ fun a => N a * ħ) g = 0) : g = 0 := by
  -- the polynomial in `ħ` and the `N_a`
  let p : MvPolynomial (Option A) ℂ := aeval (fun v => v.elim (X none) fun a => X (some a) * X none) g
  have hp (x : Option A → ℂ) : MvPolynomial.eval x p =
      MvPolynomial.eval (fun v => v.elim (x none) fun a => x (some a) * x none) g := by
    have h1 := eval_aeval x (fun v : Option A => v.elim (X none) fun a => X (some a) * X none) g
    refine h1.trans (congrArg (fun y => MvPolynomial.eval y g) (funext fun v => ?_))
    cases v <;> simp
  have h0 : p = 0 := by
    refine funext_set (fun v => v.elim {0}ᶜ fun a => Set.range fun m : ℕ => ((n a + m : ℕ) : ℂ)) (fun v => ?_)
      fun x hx => ?_
    · cases v with
      | none => exact (Set.finite_singleton (0 : ℂ)).infinite_compl
      | some a => exact Set.infinite_range_of_injective fun m m' h2 => Nat.add_left_cancel (Nat.cast_injective h2)
    · have h2 : x none ≠ 0 := hx none trivial
      choose m hm using fun a => hx (some a) trivial
      rw [hp, map_zero]
      -- only the variables of `g` matter
      let N (a : A) : ℕ := if some a ∈ g.vars then n a + m a else n a
      refine Eq.trans (eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl) (h (x none) N h2 (fun a => ?_) ?_)
      · cases v with
        | none => rfl
        | some a =>
          change x (some a) * x none = (N a : ℂ) * x none
          rw [← hm a, show N a = n a + m a from ite_eq_left hv]
      · dsimp only [N]
        split_ifs
        · exact Nat.le_add_right _ _
        · exact le_rfl
      · refine (g.vars.finite_toSet.preimage (Option.some_injective A).injOn).subset fun a ha => ?_
        by_contra h3
        exact ha (ite_eq_right h3)
  refine funext_set (fun v => v.elim {0}ᶜ fun _ => Set.univ) (fun v => ?_) fun x hx => ?_
  · cases v with
    | none => exact (Set.finite_singleton (0 : ℂ)).infinite_compl
    | some a => exact Set.infinite_univ
  · have h2 : x none ≠ 0 := hx none trivial
    have h3 := hp fun v => v.elim (x none) fun a => x (some a) / x none
    rw [h0, map_zero] at h3
    rw [map_zero, h3]
    refine congrArg (fun y => MvPolynomial.eval y g) (funext fun v => ?_)
    cases v with
    | none => rfl
    | some a => exact (div_mul_cancel₀ _ h2).symm

/-- The value for a complex loop parameter `ħ`. The number of the indices of the type `f` does not matter, if `ν_f` does
not occur. -/
theorem loopValue_number (ħ : ℂ) (g : MvPolynomial (Option A) ℂ) (hg : oneAt f g = g) (r : R) {N N' : A → ℕ}
    (hN : ∀ a, a ≠ f → N a = N' a) : loopValue f (P.atNumber ħ) N (g ⊗ₜ[ℂ] r) =
      MvPolynomial.eval (fun v : Option A => v.elim ħ fun a => (N' a : ℂ) * ħ) g • r := by
  have h1 : (aeval (point (P.atNumber ħ) (Function.update N f 1))).comp ((unfolding f).comp (oneAt f)) =
      ((Algebra.ofId ℂ (Subalgebra.center ℂ R)).comp
        (aeval fun v : Option A => v.elim ħ fun a => (N' a : ℂ) * ħ)).comp (oneAt f) := algHom_ext fun v => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
    split_ifs with hv
    · simp only [map_one]
    · cases v with
      | none =>
        rw [unfolding, aeval_X, Option.elim_none, aeval_X, AlgHom.comp_apply, aeval_X, Option.elim_none]
        refine Subtype.ext ?_
        change ((Function.update N f 1 f : Subalgebra.center ℂ R) : R) * algebraMap ℂ R ħ = algebraMap ℂ R ħ
        rw [Function.update_self, Nat.cast_one]
        exact one_mul _
      | some a =>
        have ha : a ≠ f := fun h => hv (congrArg some h)
        rw [unfolding, aeval_X, Option.elim_some, aeval_X, AlgHom.comp_apply, aeval_X, Option.elim_some]
        refine Subtype.ext ?_
        change ((Function.update N f 1 a : Subalgebra.center ℂ R) : R) * algebraMap ℂ R ħ = algebraMap ℂ R (N' a * ħ)
        rw [Function.update_of_ne ha, hN a ha, map_mul, map_natCast]
        exact congrArg (· * _) (map_natCast (Subalgebra.center ℂ R).val (N' a))
  have h2 := DFunLike.congr_fun h1 g
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hg, AlgHom.comp_apply] at h2
  rw [loopValue, AlgHom.comp_apply, specialize_tmul, value_tmul, h2, Algebra.smul_def]
  rfl

/-- **The values determine a coefficient without `ν_f`**, also in a tensor product. It is enough to know them for
complex loop parameters `ħ ≠ 0`, for one index of the type `f`, and for numbers of the other indices which are not
smaller than given numbers and different from them for finitely many types. -/
theorem eq_zero_of_loopValues {M : Type} [AddCommGroup M] [Module ℂ M] (n : A → ℕ) (x : M ⊗[ℂ] Coeff A R)
    (hx : (atOne f).toLinearMap.lTensor M x = x)
    (h : ∀ (ħ : ℂ) (N : A → ℕ), ħ ≠ 0 → (∀ a, a ≠ f → n a ≤ N a) → {a | N a ≠ n a}.Finite → N f = 1 →
      (loopValue f (P.atNumber ħ) N).toLinearMap.lTensor M x = 0) : x = 0 := by
  let E : M ⊗[ℂ] Coeff A R ≃ₗ[ℂ] MvPolynomial (Option A) ℂ ⊗[ℂ] (M ⊗[ℂ] R) := TensorProduct.leftComm ℂ M _ R
  refine E.map_eq_zero_iff.mp (parameterCoeff_ext fun w => loop_eq_zero n _ fun ħ N h1 h2 h3 => ?_)
  let N₁ := Function.update N f 1
  have hN (a : A) (ha : a ≠ f) : N₁ a = N a := Function.update_of_ne ha _ _
  have key (x : M ⊗[ℂ] Coeff A R) : MvPolynomial.eval (fun v : Option A => v.elim ħ fun a => (N a : ℂ) * ħ)
      (parameterCoeff w (E ((atOne f).toLinearMap.lTensor M x))) =
        w ((loopValue f (P.atNumber ħ) N₁).toLinearMap.lTensor M ((atOne f).toLinearMap.lTensor M x)) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m c =>
      induction c using TensorProduct.inductionOn with
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul g r =>
        rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, atOne_tmul, LinearMap.lTensor_tmul,
          AlgHom.toLinearMap_apply, loopValue_number P ħ _ (oneAt_oneAt f g) r hN]
        change MvPolynomial.eval _ (parameterCoeff w (oneAt f g ⊗ₜ (m ⊗ₜ r))) = _
        rw [parameterCoeff_tmul, tmul_smul, smul_eval, map_smul, smul_eq_mul, mul_comm]
  have h4 := key x
  rw [hx] at h4
  rw [h4, h ħ N₁ h1 (fun a ha => (h2 a).trans (hN a ha).ge) ((h3.union (Set.finite_singleton f)).subset fun a ha => ?_)
    (Function.update_self _ _ _), map_zero]
  by_cases h5 : a = f
  · exact .inr h5
  · exact .inl (by rwa [Set.mem_ofPred_eq, hN a h5] at ha)

end Coeff

end HTProof.Uniform
end

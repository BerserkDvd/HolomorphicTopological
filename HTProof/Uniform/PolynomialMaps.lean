module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import HTProof.Uniform.GenusParts

/-!
# Polynomial maps and the powers of `ħ²`

Layers A and F, for statement M4 (a) of `SPEC.md`, section 8. A polynomial map over a commutative ring `Λ` is a finite
sum of vectors times values of multilinear maps over `Λ` (`PolynomialMap`). The vector fields on the uniform couplings
are such maps of the coefficients of the words, where `Λ` is the ring of the polynomials in `ħ²` and the `ν_a`. So the
powers of `ħ²` in the coefficients can be taken out of the terms.

* `PolynomialMap.hasDerivAt`: the derivative of the polynomial map `F` at `a` in the direction `b` is `F.deriv a b`.
* `PolynomialMap.eval_congr`, `PolynomialMap.deriv_congr`: the coefficients of `(ħ²)^0` in `F(a)` and in the derivative
  depend only on the coefficients of `(ħ²)^0` in `a` and `b`.
* `PolynomialMap.eval_genus`: for `k > 0` the coefficient of `(ħ²)^k` in `F(c)` is the coefficient of `(ħ²)^0` in the
  derivative of `F` at `c_0` in the direction `c_k`, plus a function of `c_0, …, c_(k-1)`. Here `c_j` is the coefficient
  of `(ħ²)^j` in `c`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open TensorProduct
open scoped Classical

/-! ## Polynomial maps -/

/-- **The expansion of a multilinear map** at `a + z b` in powers of `z`. The last sum is over the sets `s` of at least
two arguments, and `b` is in the place of `a` in the arguments in `s`. -/
theorem multilinear_expand {Λ J N : Type*} [CommRing Λ] [Fintype J] [DecidableEq J] {M : J → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module Λ (M j)] [AddCommGroup N] [Module Λ N]
    (μ : MultilinearMap (RingHom.id Λ) M N) (a b : ∀ j, M j) (z : Λ) : μ (a + z • b) =
      μ a + z • μ.linearDeriv a b + ∑ s : Finset J with 2 ≤ s.card, z ^ s.card • μ (s.piecewise b a) := by
  rw [μ.map_add_eq_map_add_linearDeriv_add, map_smul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  have h := μ.map_piecewise_smul (fun _ => z) (s.piecewise b a) s
  rw [Finset.prod_const] at h
  refine Eq.trans (congrArg μ (funext fun j => ?_)) h
  by_cases hj : j ∈ s
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hj, Pi.smul_apply]
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hj]

/-- **A polynomial map** of variables `c i` in a module `S` over the commutative ring `Λ`: a finite sum of terms
`y ⊗ μ(c i₁, …, c i_n)`, where `y` is a vector in `V` and `μ` is multilinear over `Λ`. -/
structure PolynomialMap (Λ I S V : Type) [CommRing Λ] [AddCommGroup S] [Module Λ S] where
  /-- The terms. -/
  Term : Type
  finite : Fintype Term
  /-- The vector of a term. -/
  vector : Term → V
  /-- The degree of a term. -/
  degree : Term → ℕ
  /-- The variables of a term. -/
  place : ∀ j, Fin (degree j) → I
  /-- The multilinear map of a term. -/
  form : ∀ j, MultilinearMap (RingHom.id Λ) (fun _ : Fin (degree j) => S) S

attribute [instance] PolynomialMap.finite

section Values

variable {Λ I S V : Type} [CommRing Λ] [AddCommGroup S] [Module Λ S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]

/-- The value of a polynomial map. -/
def PolynomialMap.eval (F : PolynomialMap Λ I S V) (c : I → S) : V ⊗[ℂ] S :=
  ∑ j, F.vector j ⊗ₜ[ℂ] F.form j (c ∘ F.place j)

variable (Λ) in
/-- The function `E` of the variables `c i` is the value of a polynomial map over `Λ`. -/
def IsPolynomialMap (E : (I → S) → V ⊗[ℂ] S) : Prop := ∃ F : PolynomialMap Λ I S V, ∀ c, E c = F.eval c

namespace IsPolynomialMap

variable {E E' : (I → S) → V ⊗[ℂ] S}

theorem term (y : V) {n : ℕ} (μ : MultilinearMap (RingHom.id Λ) (fun _ : Fin n => S) S) (u : Fin n → I) :
    IsPolynomialMap Λ fun c : I → S => y ⊗ₜ[ℂ] μ (c ∘ u) :=
  ⟨⟨Unit, inferInstance, fun _ => y, fun _ => n, fun _ => u, fun _ => μ⟩,
    fun c => (Fintype.sum_unique fun _ : Unit => y ⊗ₜ[ℂ] μ (c ∘ u)).symm⟩

theorem zero : IsPolynomialMap Λ fun _ : I → S => (0 : V ⊗[ℂ] S) :=
  ⟨⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.rec, Empty.rec⟩, fun _ => rfl⟩

theorem sum {J : Type} [Fintype J] {E : J → (I → S) → V ⊗[ℂ] S} (h : ∀ j, IsPolynomialMap Λ (E j)) :
    IsPolynomialMap Λ fun c => ∑ j, E j c := by
  choose F hF using h
  refine ⟨⟨Σ j, (F j).Term, inferInstance, fun x => (F x.1).vector x.2, fun x => (F x.1).degree x.2,
    fun x => (F x.1).place x.2, fun x => (F x.1).form x.2⟩, fun c => ?_⟩
  exact Eq.trans (Finset.sum_congr rfl fun j _ => hF j c) (Eq.symm (Fintype.sum_sigma _))

theorem add (h : IsPolynomialMap Λ E) (h' : IsPolynomialMap Λ E') : IsPolynomialMap Λ fun c => E c + E' c := by
  obtain ⟨F, hF⟩ := sum (E := fun b : Bool => if b then E else E') (Bool.forall_bool.mpr ⟨h', h⟩)
  exact ⟨F, fun c => (Fintype.sum_bool _).symm.trans (hF c)⟩

theorem smul (h : IsPolynomialMap Λ E) (z : ℂ) : IsPolynomialMap Λ fun c => z • E c := by
  obtain ⟨F, hF⟩ := h
  refine ⟨{ F with vector := fun j => z • F.vector j }, fun c => ?_⟩
  change z • E c = _
  rw [hF, PolynomialMap.eval, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_tmul' _ _ _

/-- A polynomial map of some of the variables. -/
theorem comp {I' : Type} (h : IsPolynomialMap Λ E) (u : I → I') : IsPolynomialMap Λ fun c : I' → S => E (c ∘ u) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨{ F with place := fun j => u ∘ F.place j }, fun c => hF _⟩

end IsPolynomialMap

namespace PolynomialMap

variable [Algebra ℂ Λ] [IsScalarTower ℂ Λ S] (F : PolynomialMap Λ I S V)

/-- **The derivative of a polynomial map** at `a`, a linear map of the direction `b`. In each term `b` is in the place
of `a` in one of the arguments, and the sum is over these arguments. -/
def deriv (a : I → S) : (I → S) →ₗ[ℂ] V ⊗[ℂ] S where
  toFun b := ∑ j, F.vector j ⊗ₜ[ℂ] (F.form j).linearDeriv (a ∘ F.place j) (b ∘ F.place j)
  map_add' b b' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (congrArg _ (map_add _ _ _)).trans (tmul_add _ _ _)
  map_smul' z b := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.smul_sum.symm
    have h : (z • b) ∘ F.place j = algebraMap ℂ Λ z • (b ∘ F.place j) :=
      funext fun _ => (algebraMap_smul Λ z _).symm
    rw [h, map_smul, algebraMap_smul, tmul_smul]
    rfl

theorem deriv_apply (a b : I → S) :
    F.deriv a b = ∑ j, F.vector j ⊗ₜ[ℂ] (F.form j).linearDeriv (a ∘ F.place j) (b ∘ F.place j) := rfl

/-- **The derivative** of the function `z ↦ F(a + z b)` of a complex variable at `z = 0` is `F.deriv a b`. This is
stated for the values of an arbitrary linear functional `w`. -/
theorem hasDerivAt (w : V ⊗[ℂ] S →ₗ[ℂ] ℂ) (a b : I → S) :
    HasDerivAt (fun z : ℂ => w (F.eval (a + z • b))) (w (F.deriv a b)) 0 := by
  simp only [eval, deriv_apply, map_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  let u : S →ₗ[ℂ] ℂ := w.comp (TensorProduct.mk ℂ V S (F.vector j))
  let a' := a ∘ F.place j
  let b' := b ∘ F.place j
  have h (z : ℂ) (c : S) : u (algebraMap ℂ Λ z • c) = z * u c := by rw [algebraMap_smul, map_smul, smul_eq_mul]
  have h1 (z : ℂ) : w (F.vector j ⊗ₜ[ℂ] F.form j ((a + z • b) ∘ F.place j)) = u (F.form j a') +
      z * u ((F.form j).linearDeriv a' b') + ∑ s : Finset (Fin (F.degree j)) with 2 ≤ s.card,
        z ^ s.card * u (F.form j (s.piecewise b' a')) := by
    have h2 : (a + z • b) ∘ F.place j = a' + algebraMap ℂ Λ z • b' :=
      funext fun v => congrArg (a' v + ·) (algebraMap_smul Λ z (b' v)).symm
    change u _ = _
    rw [h2, multilinear_expand, map_add, map_add, h, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    rw [← map_pow, h]
  simp only [h1]
  refine (((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _ |>.add
    (HasDerivAt.fun_sum fun s _ => (hasDerivAt_pow _ _).mul_const _)).congr_deriv ?_
  rw [one_mul]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun s hs => ?_)
  have h2 := (Finset.mem_filter.mp hs).2
  rw [zero_pow (by omega), mul_zero, zero_mul]

end PolynomialMap

end Values

/-! ## The powers of `ħ²` -/

variable {A R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]

/-- The variable `ħ²` of the polynomials in `ħ²` and the `ν_a`. -/
abbrev genusVariable (A : Type) : MvPolynomial (Option A) ℂ := MvPolynomial.X none

/-- **The multiplication with `(ħ²)^k`**, from the polynomials in the `ν_a` to the polynomials in `ħ²` and the `ν_a`. -/
def Boundary.atGenus (k : ℕ) : Boundary A R →ₗ[ℂ] Coeff A R :=
  ((LinearMap.mulLeft ℂ (genusVariable A ^ k)).comp (MvPolynomial.rename some).toLinearMap).rTensor R

theorem Boundary.atGenus_tmul (k : ℕ) (f : MvPolynomial A ℂ) (r : R) :
    Boundary.atGenus k (f ⊗ₜ[ℂ] r) = (genusVariable A ^ k * MvPolynomial.rename some f) ⊗ₜ[ℂ] r := rfl

namespace Coeff

/-- **The coefficient of `(ħ²)^k`**, a polynomial in the `ν_a`. -/
def part (k : ℕ) : Coeff A R →ₗ[ℂ] Boundary A R := (Finsupp.lapply k).comp genusParts.toLinearMap

/-- **The terms with a power `(ħ²)^j` for `j < k`.** -/
def below (k : ℕ) : Coeff A R →ₗ[ℂ] Coeff A R := ∑ j ∈ Finset.range k, (Boundary.atGenus j).comp (part j)

theorem genusParts_atGenus (k : ℕ) (x : Boundary A R) : genusParts (Boundary.atGenus k x) = Finsupp.single k x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.single_add]
  | tmul f r => exact genusParts_tmul k f r

theorem part_atGenus (j k : ℕ) (x : Boundary A R) : part j (Boundary.atGenus k x) = if k = j then x else 0 :=
  (congrArg (· j) (genusParts_atGenus k x)).trans Finsupp.single_apply

theorem smul_atGenus (j k : ℕ) (x : Boundary A R) :
    genusVariable A ^ j • Boundary.atGenus k x = Boundary.atGenus (j + k) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
  | tmul f r =>
    rw [Boundary.atGenus_tmul, Boundary.atGenus_tmul, pow_add, mul_assoc]
    rfl

/-- A polynomial is the sum of its terms with the different powers of `ħ²`. -/
theorem sum_atGenus (c : Coeff A R) : ∑ k ∈ (genusParts c).support, Boundary.atGenus k (part k c) = c := by
  refine genusParts.injective ((map_sum _ _ _).trans ?_)
  simp only [genusParts_atGenus]
  exact Finsupp.sum_single _

theorem part_smul (j : ℕ) (c : Coeff A R) (k : ℕ) :
    part k (genusVariable A ^ j • c) = if j ≤ k then part (k - j) c else 0 := by
  rw [← sum_atGenus c, Finset.smul_sum, map_sum, map_sum]
  simp only [smul_atGenus, part_atGenus]
  split_ifs with h
  · exact Finset.sum_congr rfl fun i _ => ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem part_below (k : ℕ) (c : Coeff A R) (j : ℕ) : part j (below k c) = if j < k then part j c else 0 := by
  rw [below, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.comp_apply, part_atGenus, Finset.sum_ite_eq', Finset.mem_range]

/-- The other terms are a multiple of `(ħ²)^k`. -/
theorem exists_above (k : ℕ) (c : Coeff A R) :
    ∃ x, c = below k c + genusVariable A ^ k • x ∧ part 0 x = part k c := by
  let x := genusParts.symm ((genusParts c).comapDomain (· + k) (add_left_injective k).injOn)
  have h (j : ℕ) : part j x = part (j + k) c :=
    (DFunLike.congr_fun (genusParts.apply_symm_apply _) j).trans (Finsupp.comapDomain_apply _ _ _ _)
  refine ⟨x, genusParts.injective (Finsupp.ext fun j => ?_), (h 0).trans (by rw [zero_add])⟩
  change part j c = part j _
  rw [map_add, part_below, part_smul, h]
  rcases lt_or_ge j k with h1 | h1
  · rw [ite_eq_left h1, ite_eq_right h1.not_ge, add_zero]
  · rw [ite_eq_right h1.not_gt, ite_eq_left h1, zero_add, Nat.sub_add_cancel h1]

end Coeff

/-- The coefficient of `(ħ²)^k` for coefficients in `V`. -/
theorem genusExpansion_eq (y : V ⊗[ℂ] Coeff A R) (k : ℕ) : genusExpansion y k = (Coeff.part k).lTensor V y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
  | tmul v c => exact genusExpansion_apply v c k

/-! ## The powers of `ħ²` in the values of a polynomial map -/

section Form

variable {n : ℕ} (μ : MultilinearMap (RingHom.id (MvPolynomial (Option A) ℂ)) (fun _ : Fin n => Coeff A R) (Coeff A R))

/-- The terms with a power of `ħ²` less than `2 k` in the value of a multilinear map at `a + (ħ²)^k b`. -/
theorem part_form (a b : Fin n → Coeff A R) {j k : ℕ} (h : j < 2 * k) : Coeff.part j (μ (a + genusVariable A ^ k • b)) =
    Coeff.part j (μ a) + Coeff.part j (genusVariable A ^ k • μ.linearDeriv a b) := by
  rw [multilinear_expand, map_add, map_add, add_eq_left, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h1 := Nat.mul_le_mul_left k (Finset.mem_filter.mp hs).2
  rw [← pow_mul, Coeff.part_smul, ite_eq_right (by omega)]

/-- The coefficient of `(ħ²)^0` in the value of a multilinear map depends only on those in the arguments. -/
theorem form_congr {a b : Fin n → Coeff A R} (h : ∀ v, Coeff.part 0 (a v) = Coeff.part 0 (b v)) :
    Coeff.part 0 (μ a) = Coeff.part 0 (μ b) := by
  have h1 (a : Fin n → Coeff A R) :
      Coeff.part 0 (μ a) = Coeff.part 0 (μ fun v => Boundary.atGenus 0 (Coeff.part 0 (a v))) := by
    choose x hx using fun v => Coeff.exists_above 1 (a v)
    have h2 : a = (fun v => Boundary.atGenus 0 (Coeff.part 0 (a v))) + genusVariable A ^ 1 • x :=
      funext fun v => (hx v).1.trans (congrArg (· + _) (by rw [Coeff.below, Finset.sum_range_one]; rfl))
    conv_lhs => rw [h2]
    rw [part_form μ _ _ (by omega), Coeff.part_smul, ite_eq_right (by omega), add_zero]
  rw [h1 a, h1 b]
  simp only [h]

end Form

namespace PolynomialMap

variable {I : Type} (F : PolynomialMap (MvPolynomial (Option A) ℂ) I (Coeff A R) V)

/-- **The coefficient of `(ħ²)^0` in a value** depends only on the coefficients of `(ħ²)^0` in the variables. -/
theorem eval_congr {a a' : I → Coeff A R} (h : ∀ i, Coeff.part 0 (a i) = Coeff.part 0 (a' i)) :
    (Coeff.part 0).lTensor V (F.eval a) = (Coeff.part 0).lTensor V (F.eval a') := by
  rw [eval, eval, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (F.vector j ⊗ₜ[ℂ] ·) (form_congr (F.form j) fun v => h (F.place j v))

/-- **The coefficient of `(ħ²)^0` in a derivative** depends only on the coefficients of `(ħ²)^0` in the variables and in
the direction. -/
theorem deriv_congr {a a' b b' : I → Coeff A R} (h : ∀ i, Coeff.part 0 (a i) = Coeff.part 0 (a' i))
    (h' : ∀ i, Coeff.part 0 (b i) = Coeff.part 0 (b' i)) :
    (Coeff.part 0).lTensor V (F.deriv a b) = (Coeff.part 0).lTensor V (F.deriv a' b') := by
  rw [deriv_apply, deriv_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => congrArg (F.vector j ⊗ₜ[ℂ] ·) ?_
  rw [MultilinearMap.linearDeriv_apply, MultilinearMap.linearDeriv_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => form_congr (F.form j) fun v' => ?_
  by_cases hv : v' = v
  · subst hv
    rw [Function.update_self, Function.update_self]
    exact h' _
  · rw [Function.update_of_ne hv, Function.update_of_ne hv]
    exact h _

/-- **The coefficient of `(ħ²)^k` in `F(a + (ħ²)^k b)`** for `k > 0`. The contribution of `b` is the derivative, and
only the coefficients of `(ħ²)^0` in `a` and `b` matter for it. -/
theorem eval_add {k : ℕ} (hk : 0 < k) (a b : I → Coeff A R) :
    (Coeff.part k).lTensor V (F.eval (a + genusVariable A ^ k • b)) =
      (Coeff.part k).lTensor V (F.eval a) + (Coeff.part 0).lTensor V (F.deriv a b) := by
  rw [eval, eval, deriv_apply, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Eq.trans ?_ (tmul_add _ _ _)
  refine congrArg (F.vector j ⊗ₜ[ℂ] ·) ((part_form (F.form j) (a ∘ F.place j) (b ∘ F.place j) (by omega)).trans ?_)
  rw [Coeff.part_smul, ite_eq_left le_rfl, Nat.sub_self]

/-- **The coefficient of `(ħ²)^k` in `F(c)`** for `k > 0`. It is the coefficient of `(ħ²)^0` in the derivative of `F` at
`c_0` in the direction `c_k`, plus the coefficient of `(ħ²)^k` in the value of `F` at the terms of `c` with a power
`(ħ²)^j` for `j < k`. -/
theorem eval_genus {k : ℕ} (hk : 0 < k) (c : I → Coeff A R) : (Coeff.part k).lTensor V (F.eval c) =
    (Coeff.part 0).lTensor V (F.deriv (fun i => Boundary.atGenus 0 (Coeff.part 0 (c i)))
      fun i => Boundary.atGenus 0 (Coeff.part k (c i))) +
        (Coeff.part k).lTensor V (F.eval fun i => Coeff.below k (c i)) := by
  choose b hb using fun i => Coeff.exists_above k (c i)
  conv_lhs => rw [show c = (fun i => Coeff.below k (c i)) + genusVariable A ^ k • b from funext fun i => (hb i).1]
  rw [F.eval_add hk, add_comm]
  refine congrArg (· + _) (F.deriv_congr (fun i => ?_) fun i => ?_)
  · rw [Coeff.part_below, ite_eq_left hk, Coeff.part_atGenus, ite_eq_left rfl]
  · rw [(hb i).2, Coeff.part_atGenus, ite_eq_left rfl]

end PolynomialMap

end HTProof.Uniform
end

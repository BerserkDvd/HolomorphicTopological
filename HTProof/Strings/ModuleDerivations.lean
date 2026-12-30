module

public import HTProof.Strings.Algebra
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Derivations of the algebra of cyclic words with coefficients

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. Let `B` be a space of coefficients with an
involution `θ`, the sign of the parity. The space `Str odd ⊗ B` is a module over the algebra `Str odd` of cyclic words
from both sides. The multiplication from the left is `x • (w ⊗ c) = x w ⊗ c`. For the multiplication from the right `y`
has to pass the coefficient, so `(w ⊗ c) · y = (-1)^(|c| |y|) w y ⊗ c` (`rightMul`).

A derivation of parity `k` with values in `Str odd ⊗ B` (`IsDerivation`) is given by its values on the words
(`tensorDeriv`). These can be prescribed, if they change by the sign of Koszul for a rotation of the word and have the
right parity (`isDerivation_tensorDeriv`). If their coefficients are in a subspace of `B`, all values of the derivation
have coefficients in this subspace (`tensorDeriv_mem`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Pairing.Koszul (negOne_sq)
open TensorProduct

variable {I : Type} {odd : I → Bool}

/-! ## The even and the odd part -/

theorem twist_zero_apply (x : Str odd) : twist odd 0 x = x := by
  induction x using str_induction with
  | scalar z => rw [AlgHom.commutes]
  | add x y hx hy => rw [map_add, hx, hy]
  | cons w x ih => rw [map_mul, ih, twist_word, zero_mul, pow_zero, one_smul]

theorem twist_succ (k : ℕ) (x : Str odd) : twist odd (k + 1) x = twist odd k (twist odd 1 x) := by
  induction x using str_induction with
  | scalar z => simp only [AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | cons w x ih =>
    rw [map_mul, map_mul, map_mul, ih, twist_word, twist_word, map_smul, twist_word, smul_smul, ← pow_add]
    congr 3
    ring

theorem twist_twist (x : Str odd) : twist odd 1 (twist odd 1 x) = x := by
  induction x using str_induction with
  | scalar z => simp only [AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | cons w x ih => rw [map_mul, map_mul, ih, twist_word, map_smul, twist_word, smul_smul, negOne_sq, one_smul]

/-- For the parity of an element it is enough to know the action of `twist odd 1`. -/
theorem Hom.of_one {k : ℕ} {x : Str odd} (h : twist odd 1 x = (-1 : ℂ) ^ k • x) : Hom odd k x := by
  intro l
  induction l with
  | zero => rw [twist_zero_apply, zero_mul, pow_zero, one_smul]
  | succ l ih => rw [twist_succ, h, map_smul, ih, smul_smul, ← pow_add, Nat.succ_mul, add_comm k]

/-- Every element is the sum of an even and an odd one. -/
theorem exists_parts (x : Str odd) : ∃ y z, Hom odd 0 y ∧ Hom odd 1 z ∧ x = y + z := by
  refine ⟨(2 : ℂ)⁻¹ • (x + twist odd 1 x), (2 : ℂ)⁻¹ • (x - twist odd 1 x), .of_one ?_, .of_one ?_, ?_⟩
  · rw [map_smul, map_add, twist_twist, pow_zero, one_smul, add_comm]
  · rw [map_smul, map_sub, twist_twist, pow_one, neg_one_smul, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ## The multiplication from the right -/

/-- Maps of the two factors of a tensor product commute. -/
theorem lTensor_rTensor {V W B C : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] (f : V →ₗ[ℂ] W) (g : B →ₗ[ℂ] C) (m : V ⊗[ℂ] B) :
    g.lTensor W (f.rTensor B m) = f.rTensor C (g.lTensor V m) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

variable {B : Type} [AddCommGroup B] [Module ℂ B] (θ : B →ₗ[ℂ] B)

/-- **The multiplication from the right** on the words with coefficients, `(w ⊗ c) · y = (-1)^(|c| |y|) w y ⊗ c`. The
even part `(y + twist odd 1 y) / 2` of `y` passes the coefficient without a sign. The odd part `(y - twist odd 1 y) / 2`
passes it with the sign `θ` of its parity. For elements `y` with a parity see `rightMul_tmul`. -/
def rightMul (y : Str odd) : Str odd ⊗[ℂ] B →ₗ[ℂ] Str odd ⊗[ℂ] B :=
  (2 : ℂ)⁻¹ • (TensorProduct.map (LinearMap.mulRight ℂ (y + twist odd 1 y)) LinearMap.id +
    TensorProduct.map (LinearMap.mulRight ℂ (y - twist odd 1 y)) θ)

/-- The sign of the parity of a word together with its coefficient. -/
def totalTwist : Str odd ⊗[ℂ] B →ₗ[ℂ] Str odd ⊗[ℂ] B := TensorProduct.map (twist odd 1).toLinearMap θ

variable {θ}

theorem rightMul_apply (y x : Str odd) (c : B) : rightMul θ y (x ⊗ₜ[ℂ] c) =
    (2 : ℂ)⁻¹ • ((x * (y + twist odd 1 y)) ⊗ₜ[ℂ] c + (x * (y - twist odd 1 y)) ⊗ₜ[ℂ] θ c) := rfl

theorem rightMul_add (y z : Str odd) (m : Str odd ⊗[ℂ] B) :
    rightMul θ (y + z) m = rightMul θ y m + rightMul θ z m := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [map_add, map_add, map_add, h, h', add_add_add_comm]
  | tmul x c =>
    rw [rightMul_apply, rightMul_apply, rightMul_apply, map_add, add_add_add_comm, mul_add x (y + _), add_sub_add_comm,
      mul_add x (y - _), add_tmul, add_tmul, add_add_add_comm, smul_add]

theorem rightMul_smul (z : ℂ) (y : Str odd) (m : Str odd ⊗[ℂ] B) :
    rightMul θ (z • y) m = z • rightMul θ y m := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [map_add, map_add, h, h', smul_add]
  | tmul x c =>
    rw [rightMul_apply, rightMul_apply, map_smul, ← smul_add, ← smul_sub, mul_smul_comm, mul_smul_comm, ← smul_tmul',
      ← smul_tmul', ← smul_add, smul_comm]

theorem rightMul_one (m : Str odd ⊗[ℂ] B) : rightMul θ 1 m = m := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [map_add, h, h']
  | tmul x c =>
    rw [rightMul_apply, map_one, sub_self, mul_zero, zero_tmul, add_zero, mul_add, mul_one, ← two_smul ℂ x,
      ← smul_tmul', smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The multiplication from the right by an element with a parity.** -/
theorem rightMul_tmul {k : ℕ} {y : Str odd} (hθ : ∀ c, θ (θ c) = c) (hy : Hom odd k y) (x : Str odd) (c : B) :
    rightMul θ y (x ⊗ₜ[ℂ] c) = (x * y) ⊗ₜ[ℂ] (θ ^ k) c := by
  have h1 := hy 1
  rw [one_mul] at h1
  have h2 (z : Str odd) (c : B) : (2 : ℂ)⁻¹ • ((x * (z + z)) ⊗ₜ[ℂ] c) = (x * z) ⊗ₜ[ℂ] c := by
    rw [← two_smul ℂ z, mul_smul_comm, ← smul_tmul', smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have h3 : θ * θ = 1 := LinearMap.ext hθ
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨j, rfl⟩ := hk
    rw [rightMul_apply, h1, Even.neg_one_pow ⟨j, rfl⟩, one_smul, sub_self, mul_zero, zero_tmul, add_zero, h2, ← two_mul,
      pow_mul, pow_two, h3, one_pow]
    rfl
  · obtain ⟨j, rfl⟩ := hk
    rw [rightMul_apply, h1, Odd.neg_one_pow ⟨j, rfl⟩, neg_one_smul, add_neg_cancel, sub_neg_eq_add, mul_zero, zero_tmul,
      zero_add, h2, pow_succ, pow_mul, pow_two, h3, one_pow, one_mul]

/-- The two multiplications commute. -/
theorem rightMul_smul_left (x y : Str odd) (m : Str odd ⊗[ℂ] B) : rightMul θ y (x • m) = x • rightMul θ y m := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
  | tmul x' c =>
    rw [smul_tmul', rightMul_apply, rightMul_apply, smul_comm x, smul_add x, smul_tmul' x, smul_tmul' x, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]

variable (hθ : ∀ c, θ (θ c) = c)
include hθ

/-- The multiplication from the right by a product. -/
theorem rightMul_mul (x y : Str odd) (m : Str odd ⊗[ℂ] B) :
    rightMul θ (x * y) m = rightMul θ y (rightMul θ x m) := by
  -- it is enough to consider elements with a parity
  have h {j k : ℕ} {x y : Str odd} (hx : Hom odd j x) (hy : Hom odd k y) :
      rightMul θ (x * y) m = rightMul θ y (rightMul θ x m) := by
    induction m using TensorProduct.inductionOn with
    | add m m' h h' => simp only [map_add, h, h']
    | tmul w c =>
      rw [rightMul_tmul hθ (hx.mul hy), rightMul_tmul hθ hx, rightMul_tmul hθ hy, mul_assoc, add_comm j, pow_add]
      rfl
  obtain ⟨x₀, x₁, h0, h1, rfl⟩ := exists_parts x
  obtain ⟨y₀, y₁, h2, h3, rfl⟩ := exists_parts y
  simp only [add_mul, mul_add, rightMul_add, map_add, h h0 h2, h h0 h3, h h1 h2, h h1 h3]
  abel

omit hθ in
theorem totalTwist_tmul (x : Str odd) (c : B) : totalTwist θ (x ⊗ₜ[ℂ] c) = twist odd 1 x ⊗ₜ[ℂ] θ c := rfl

/-- **An element with a parity passes a word with a coefficient** with the sign of Koszul. -/
theorem rightMul_eq {j k : ℕ} {y : Str odd} (hy : Hom odd k y) {m : Str odd ⊗[ℂ] B}
    (hm : totalTwist θ m = (-1 : ℂ) ^ j • m) : rightMul θ y m = (-1 : ℂ) ^ (k * j) • y • m := by
  have h1 (l : ℕ) : (totalTwist θ ^ l) m = (-1 : ℂ) ^ (l * j) • m := by
    induction l with
    | zero => rw [pow_zero, zero_mul, pow_zero, one_smul]; rfl
    | succ l ih =>
      rw [pow_succ, mul_apply_eq_comp, hm, map_smul, ih, smul_smul, ← pow_add, Nat.succ_mul, add_comm j]
  have h2 (l : ℕ) (x : Str odd) (c : B) : (totalTwist θ ^ l) (x ⊗ₜ[ℂ] c) = twist odd l x ⊗ₜ[ℂ] (θ ^ l) c := by
    induction l generalizing x c with
    | zero => rw [pow_zero, pow_zero, twist_zero_apply]; rfl
    | succ l ih =>
      rw [pow_succ, mul_apply_eq_comp, totalTwist_tmul, ih, ← twist_succ, pow_succ, mul_apply_eq_comp]
  rw [← smul_comm y, ← h1]
  clear hm h1
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [map_add, h, h', map_add, smul_add]
  | tmul x c => rw [rightMul_tmul hθ hy, h2, smul_tmul', smul_eq_mul, hy.move]

/-! ## Derivations -/

section Derivation

variable (θ) in
omit hθ in
/-- **A derivation of parity `k`** of the algebra of cyclic words, with values in the words with coefficients. Let `x`
have the parity `|x|`. The first condition is the rule of Leibniz `D(x y) = D(x) · y + (-1)^(k |x|) x · D(y)`, where `y`
passes the coefficients of `D(x)` with the sign of Koszul (`rightMul`). The second one says that `D(x)` has the parity
`|x| + k`, together with its coefficients. For this form of the conditions see `IsDerivation.mul_of_hom` and
`IsDerivation.hom`. -/
structure IsDerivation (k : ℕ) (D : Str odd →ₗ[ℂ] Str odd ⊗[ℂ] B) : Prop where
  mul : ∀ x y, D (x * y) = rightMul θ y (D x) + twist odd k x • D y
  parity : ∀ x, totalTwist θ (D x) = (-1 : ℂ) ^ k • D (twist odd 1 x)

namespace IsDerivation

variable {k : ℕ} {D : Str odd →ₗ[ℂ] Str odd ⊗[ℂ] B} (h : IsDerivation θ k D)

omit hθ in
include h in
/-- **The rule of Leibniz** for an element with a parity. -/
theorem mul_of_hom {j : ℕ} {x : Str odd} (hx : Hom odd j x) (y : Str odd) :
    D (x * y) = rightMul θ y (D x) + (-1 : ℂ) ^ (k * j) • x • D y := by
  rw [h.mul, hx, smul_assoc]

omit hθ in
include h in
/-- **The parity of the value** of an element with a parity. -/
theorem hom {j : ℕ} {x : Str odd} (hx : Hom odd j x) : totalTwist θ (D x) = (-1 : ℂ) ^ (j + k) • D x := by
  rw [h.parity, hx, one_mul, map_smul, smul_smul, ← pow_add, add_comm]

omit hθ in
include h in
/-- A derivation of the constants is zero. -/
theorem map_one : D 1 = 0 := by
  have h1 := h.mul 1 1
  rw [mul_one, rightMul_one, _root_.map_one (twist odd k), one_smul] at h1
  exact left_eq_add.mp h1

omit hθ in
include h in
theorem smul (z : ℂ) : IsDerivation θ k (z • D) where
  mul x y := by simp only [LinearMap.smul_apply, h.mul, smul_add, map_smul, smul_comm z]
  parity x := by simp only [LinearMap.smul_apply, map_smul, h.parity, smul_comm z]

omit hθ in
theorem sum {J : Type*} (s : Finset J) {D : J → Str odd →ₗ[ℂ] Str odd ⊗[ℂ] B} (h : ∀ j, IsDerivation θ k (D j)) :
    IsDerivation θ k (∑ j ∈ s, D j) where
  mul x y := by simp only [LinearMap.sum_apply, (h _).mul, Finset.sum_add_distrib, map_sum, Finset.smul_sum]
  parity x := by simp only [LinearMap.sum_apply, map_sum, (h _).parity, Finset.smul_sum]

end IsDerivation

variable (k : ℕ) (v : List I → Str odd ⊗[ℂ] B)
  (hv : ∀ w, totalTwist θ (v w) = (-1 : ℂ) ^ (deg odd w + k) • v w) (hc : IsCyclic odd v)

variable (θ) in
omit hθ in
/-- One step of the recursion for a derivation, on pairs of an element and its value. -/
def tensorStep (w : List I) : Module.End ℂ (Str odd × (Str odd ⊗[ℂ] B)) where
  toFun x := (word odd w * x.1, rightMul θ x.1 (v w) + (-1 : ℂ) ^ (k * deg odd w) • word odd w • x.2)
  map_add' x y := by
    refine Prod.ext (mul_add _ _ _) ?_
    change rightMul θ (x.1 + y.1) (v w) + _ • _ • (x.2 + y.2) = _ + _ + (_ + _)
    rw [rightMul_add, smul_add, smul_add, add_add_add_comm]
  map_smul' z x := by
    refine Prod.ext (mul_smul_comm _ _ _) ?_
    change rightMul θ (z • x.1) (v w) + _ • _ • (z • x.2) = z • (_ + _)
    rw [rightMul_smul, smul_add, smul_comm (word odd w) z, smul_comm z ((-1 : ℂ) ^ _)]

include hv in
theorem rightMul_word (u w : List I) (x : Str odd) : rightMul θ (word odd w * x) (v u) =
    (-1 : ℂ) ^ (deg odd w * (deg odd u + k)) • word odd w • rightMul θ x (v u) := by
  rw [rightMul_mul hθ, rightMul_eq hθ (Hom.word w) (hv u), map_smul, rightMul_smul_left]

/-- The steps of the recursion generate an action of the algebra. -/
def tensorAction : Str odd →ₐ[ℂ] Module.End ℂ (Str odd × (Str odd ⊗[ℂ] B)) :=
  lift odd (tensorStep θ k v)
    (fun u w => LinearMap.ext fun x => by
      have h1 (z : Str odd) : word odd u * (word odd w * z) =
          (-1 : ℂ) ^ (deg odd u * deg odd w) • (word odd w * (word odd u * z)) := by
        rw [← mul_assoc, word_comm, smul_mul_assoc, mul_assoc]
      have h2 : word odd u • word odd w • x.2 = (-1 : ℂ) ^ (deg odd u * deg odd w) • word odd w • word odd u • x.2 := by
        rw [smul_smul, word_comm, smul_assoc, ← smul_smul]
      refine Prod.ext (h1 x.1) ?_
      change rightMul θ (word odd w * x.1) (v u) + (-1 : ℂ) ^ (k * deg odd u) • word odd u •
          (rightMul θ x.1 (v w) + (-1 : ℂ) ^ (k * deg odd w) • word odd w • x.2) =
        (-1 : ℂ) ^ (deg odd u * deg odd w) • (rightMul θ (word odd u * x.1) (v w) +
          (-1 : ℂ) ^ (k * deg odd w) • word odd w •
            (rightMul θ x.1 (v u) + (-1 : ℂ) ^ (k * deg odd u) • word odd u • x.2))
      rw [rightMul_word hθ k v hv, rightMul_word hθ k v hv]
      simp only [smul_add, smul_comm (word odd _) ((-1 : ℂ) ^ _), h2, smul_smul, ← pow_add]
      refine (add_left_comm _ _ _).trans (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)) <;>
        refine congrArg (· • _) (sign_congr ?_)
      · exact ⟨k * deg odd u + deg odd u * deg odd w, by ring⟩
      · exact ⟨k * deg odd w + deg odd u * deg odd w, by ring⟩
      · exact ⟨k * deg odd u + k * deg odd w + deg odd u * deg odd w, by ring⟩)
    (isCyclic_iff.mpr fun i u => LinearMap.ext fun x => by
      have h1 : deg odd (i :: u) = deg odd (u ++ [i]) := by simp [add_comm]
      have h2 := isCyclic_iff.mp (word_cyclic odd) i u
      refine Prod.ext ?_ ?_
      · change word odd (i :: u) * x.1 = _ • (word odd (u ++ [i]) * x.1)
        rw [h2, smul_mul_assoc]
      · change rightMul θ x.1 (v (i :: u)) + (-1 : ℂ) ^ (k * deg odd (i :: u)) • word odd (i :: u) • x.2 =
          _ • (rightMul θ x.1 (v (u ++ [i])) + (-1 : ℂ) ^ (k * deg odd (u ++ [i])) • word odd (u ++ [i]) • x.2)
        rw [h2, isCyclic_iff.mp hc i u, map_smul, h1, smul_assoc, smul_add, smul_comm ((-1 : ℂ) ^ (k * _))])

/-- **The derivation of parity `k` with the values `v w` on the words.** -/
def tensorDeriv : Str odd →ₗ[ℂ] Str odd ⊗[ℂ] B :=
  LinearMap.snd ℂ _ _ ∘ₗ LinearMap.applyₗ (1, 0) ∘ₗ (tensorAction hθ k v hv hc).toLinearMap

theorem tensorAction_one (x : Str odd) :
    tensorAction hθ k v hv hc x (1, 0) = (x, tensorDeriv hθ k v hv hc x) := by
  refine Prod.ext ?_ rfl
  induction x using str_induction with
  | scalar z => rw [AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_mk, Algebra.algebraMap_eq_smul_one]
  | cons w x ih =>
    rw [map_mul, mul_apply_eq_comp, tensorAction, lift_word]
    exact congrArg (word odd w * ·) ih
  | add x y hx hy => rw [map_add, LinearMap.add_apply, Prod.fst_add, hx, hy]

theorem tensorDeriv_scalar (z : ℂ) : tensorDeriv hθ k v hv hc (algebraMap ℂ _ z) = 0 := by
  change (tensorAction hθ k v hv hc (algebraMap ℂ _ z) (1, 0)).2 = 0
  rw [AlgHom.commutes, Module.algebraMap_end_apply, Prod.smul_mk, smul_zero]

theorem tensorDeriv_cons (w : List I) (x : Str odd) : tensorDeriv hθ k v hv hc (word odd w * x) =
    rightMul θ x (v w) + (-1 : ℂ) ^ (k * deg odd w) • word odd w • tensorDeriv hθ k v hv hc x := by
  change (tensorAction hθ k v hv hc (word odd w * x) (1, 0)).2 = _
  rw [map_mul, mul_apply_eq_comp, tensorAction_one]
  nth_rw 1 [tensorAction]
  rw [lift_word]
  rfl

theorem tensorDeriv_word (w : List I) : tensorDeriv hθ k v hv hc (word odd w) = v w := by
  have h := tensorDeriv_cons hθ k v hv hc w 1
  rwa [mul_one, rightMul_one, ← map_one (algebraMap ℂ (Str odd)), tensorDeriv_scalar, smul_zero, smul_zero,
    add_zero] at h

/-- **The graded rule of Leibniz.** -/
theorem tensorDeriv_mul (x y : Str odd) : tensorDeriv hθ k v hv hc (x * y) =
    rightMul θ y (tensorDeriv hθ k v hv hc x) + twist odd k x • tensorDeriv hθ k v hv hc y := by
  induction x using str_induction with
  | scalar z =>
    rw [tensorDeriv_scalar, map_zero, zero_add, AlgHom.commutes, ← Algebra.smul_def, map_smul, algebraMap_smul]
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, map_add, map_add, add_smul, add_add_add_comm]
  | cons w x ih =>
    rw [mul_assoc, tensorDeriv_cons, ih, tensorDeriv_cons, map_add, rightMul_mul hθ, map_mul, twist_word, map_smul,
      rightMul_smul_left, smul_add, smul_add, ← add_assoc, smul_mul_assoc, smul_assoc, smul_smul (word odd w)]

omit hθ in
theorem totalTwist_smul (x : Str odd) (m : Str odd ⊗[ℂ] B) :
    totalTwist θ (x • m) = twist odd 1 x • totalTwist θ m := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => simp only [smul_add, map_add, h, h']
  | tmul x' c => rw [smul_tmul', smul_eq_mul, totalTwist_tmul, map_mul, totalTwist_tmul, smul_tmul', smul_eq_mul]

omit hθ in
theorem totalTwist_rightMul (y : Str odd) (m : Str odd ⊗[ℂ] B) :
    totalTwist θ (rightMul θ y m) = rightMul θ (twist odd 1 y) (totalTwist θ m) := by
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => simp only [map_add, h, h']
  | tmul x c =>
    rw [rightMul_apply, totalTwist_tmul, rightMul_apply, map_smul, map_add, totalTwist_tmul, totalTwist_tmul, map_mul,
      map_mul, map_add, map_sub]

/-- **The parity of the derivation** is that of `k`. -/
theorem tensorDeriv_parity (x : Str odd) : totalTwist θ (tensorDeriv hθ k v hv hc x) =
    (-1 : ℂ) ^ k • tensorDeriv hθ k v hv hc (twist odd 1 x) := by
  induction x using str_induction with
  | scalar z => rw [AlgHom.commutes, tensorDeriv_scalar, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | cons w x ih =>
    rw [tensorDeriv_cons, map_add, totalTwist_rightMul, hv, map_smul, map_smul, totalTwist_smul, ih, map_mul,
      twist_word, one_mul, smul_mul_assoc, map_smul, tensorDeriv_cons, smul_comm (_ • word odd w), smul_assoc]
    simp only [smul_add, smul_smul, ← pow_add]
    refine congrArg₂ (· + ·) (congrArg (fun j => (-1 : ℂ) ^ j • _) (add_comm _ _))
      (congrArg (fun j => (-1 : ℂ) ^ j • _) ?_)
    ring

/-- **The derivation with given values on the words.** -/
theorem isDerivation_tensorDeriv : IsDerivation θ k (tensorDeriv hθ k v hv hc) :=
  ⟨tensorDeriv_mul hθ k v hv hc, tensorDeriv_parity hθ k v hv hc⟩

omit hθ in
/-- The multiplication from the right respects the elements with coefficients in a subspace. -/
theorem rightMul_mem {S : Submodule ℂ B} (hS : ∀ c ∈ S, θ c ∈ S) (y : Str odd) {m : Str odd ⊗[ℂ] B}
    (hm : m ∈ S.baseChange (Str odd)) : rightMul θ y m ∈ S.baseChange (Str odd) := by
  obtain ⟨m, rfl⟩ := hm
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => rw [map_add, map_add]; exact add_mem h h'
  | tmul x c =>
    rw [LinearMap.baseChange_tmul, rightMul_apply]
    exact Submodule.smul_of_tower_mem _ _ (add_mem (Submodule.tmul_mem_baseChange_of_mem _ c.2)
      (Submodule.tmul_mem_baseChange_of_mem _ (hS _ c.2)))

/-- **The coefficients of a derivation** are in a subspace if this holds for the values on the words. -/
theorem tensorDeriv_mem {S : Submodule ℂ B} (hS : ∀ c ∈ S, θ c ∈ S) (h : ∀ w, v w ∈ S.baseChange (Str odd))
    (x : Str odd) : tensorDeriv hθ k v hv hc x ∈ S.baseChange (Str odd) := by
  induction x using str_induction with
  | scalar z => rw [tensorDeriv_scalar]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | cons w x ih =>
    rw [tensorDeriv_cons]
    exact add_mem (rightMul_mem hS x (h w)) (Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ ih))

end Derivation

end HTProof.Strings
end

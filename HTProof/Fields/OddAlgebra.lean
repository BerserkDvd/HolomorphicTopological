module

public import HTProof.Fields.OddExtension

/-!
# The algebra with an odd parameter

Layer F, for statement D1 of `SPEC.md`: the algebra of the parameters. `Ext τ` is the algebra of the
elements `a + b θ`, for `a`, `b` in `R` and the parity `τ` of `R` (`OddExtension.lean`). The linear
maps `body` and `coeff` give `a` and `b`, and they determine the element (`ext_pair`). The product
is `(a + b θ)(x + y θ) = a x + (a y + b τ(x)) θ` (`mul_pair`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.OddExtension

open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] (τ : R →ₐ[ℂ] R)

/-- The algebra of the matrices for `a + b θ`. -/
def algebra : Subalgebra ℂ (Mat R) where
  carrier := {u | ∃ a b, u = includeBase τ a + includeBase τ b * theta R}
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨x,y,rfl⟩
    exact ⟨_,_,product τ a b x y⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨x,y,rfl⟩
    exact ⟨a+x,b+y,by rw [map_add,map_add,add_mul,add_add_add_comm]⟩
  algebraMap_mem' z := ⟨algebraMap ℂ R z,0,by simp⟩

/-- **The algebra `R[θ]`** with a new odd parameter `θ`. -/
abbrev Ext := ↥(algebra τ)

/-- The element `a + b θ`. -/
def pair (a b : R) : Ext τ :=
  ⟨includeBase τ a + includeBase τ b * theta R,a,b,rfl⟩

/-- The inclusion of `R` in `R[θ]`. -/
def base : R →ₐ[ℂ] Ext τ :=
  (includeBase τ).codRestrict (algebra τ) (fun r => ⟨r,0,by simp⟩)

/-- The odd parameter `θ`. -/
def gen : Ext τ := ⟨theta R,0,1,by simp⟩

/-- The part `a` of `a + b θ`. -/
def body : Ext τ →ₗ[ℂ] R :=
  (Matrix.entryLinearMap ℂ R 0 0).comp (algebra τ).val.toLinearMap

/-- The coefficient `b` in `a + b θ`. -/
def coeff : Ext τ →ₗ[ℂ] R := (rightCoeff R).comp (algebra τ).val.toLinearMap

theorem body_pair (a b : R) : body τ (pair τ a b) = a := by
  change (includeBase τ a + includeBase τ b * theta R) 0 0 = a
  rw [Matrix.add_apply,include_apply,include_apply,Matrix.diagonal_apply_eq,Matrix.diagonal_mul]
  simp [theta]

theorem coeff_pair (a b : R) : coeff τ (pair τ a b) = b := by
  change rightCoeff R (includeBase τ a + includeBase τ b * theta R) = b
  rw [map_add,rightCoeff_base,rightCoeff_mul,zero_add]

theorem pair_body (x : Ext τ) : pair τ (body τ x) (coeff τ x) = x := by
  obtain ⟨a,b,he⟩ := x.prop
  have hx : x = pair τ a b := Subtype.ext he
  rw [hx,body_pair,coeff_pair]

/-- An element is determined by its part without `θ` and the coefficient of `θ`. -/
theorem ext_pair {x y : Ext τ} (ha : body τ x = body τ y) (hb : coeff τ x = coeff τ y) :
    x = y := by rw [← pair_body τ x,ha,hb,pair_body]

theorem pair_base (a : R) : pair τ a 0 = base τ a := by
  apply Subtype.ext
  change includeBase τ a + includeBase τ 0 * _ = includeBase τ a
  simp

theorem pair_gen : pair τ 0 1 = gen τ := by
  apply Subtype.ext
  change includeBase τ 0 + includeBase τ 1 * _ = theta R
  simp

/-- **The product** in `R[θ]`. -/
theorem mul_pair (x y : Ext τ) : x*y = pair τ (body τ x * body τ y)
    (body τ x * coeff τ y + coeff τ x * τ (body τ y)) := by
  apply Subtype.ext
  refine Eq.trans ?_ (product τ (body τ x) (coeff τ x) (body τ y) (coeff τ y))
  exact congrArg Subtype.val (congrArg₂ (· * ·) (pair_body τ x).symm (pair_body τ y).symm)

theorem body_mul (x y : Ext τ) : body τ (x*y) = body τ x * body τ y := by
  rw [mul_pair,body_pair]

theorem coeff_mul (x y : Ext τ) :
    coeff τ (x*y) = body τ x * coeff τ y + coeff τ x * τ (body τ y) := by
  rw [mul_pair,coeff_pair]

end HTProof.Pairing.OddExtension
end

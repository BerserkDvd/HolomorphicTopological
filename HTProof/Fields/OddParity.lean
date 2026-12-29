module

public import HTProof.Fields.EtaDescent
public import HTProof.Fields.OddAlgebra

/-!
# The parity of the algebra with an odd parameter

Layer F, for statement D1 of `SPEC.md`: the algebra of the parameters. The parity of `R[θ]` maps `a
+ b θ` to `τ(a) - τ(b) θ`, so `θ` is odd (`parity_gen`). If the homogeneous elements of `R` commute
up to the sign for their parities, so do those of `R[θ]` (`parity_graded`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.OddExtension

open Koszul
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] (τ : R →ₐ[ℂ] R)

theorem body_base (x : R) : body τ (base τ x) = x := by rw [← pair_base,body_pair]
theorem coeff_base (x : R) : coeff τ (base τ x) = 0 := by rw [← pair_base,coeff_pair]
theorem body_one : body τ 1 = 1 := by simpa using body_base τ 1
theorem coeff_one : coeff τ 1 = 0 := by simpa using coeff_base τ 1

/-- **The parity of `R[θ]`**: `a + b θ ↦ τ(a) - τ(b) θ`. -/
def parity : Ext τ →ₐ[ℂ] Ext τ where
  toFun x := pair τ (τ (body τ x)) (-τ (coeff τ x))
  map_zero' := by apply ext_pair τ <;> simp [body_pair,coeff_pair]
  map_one' := by apply ext_pair τ <;> simp [body_pair,coeff_pair,body_one,coeff_one]
  map_add' x y := by
    apply ext_pair τ
    · rw [body_pair,map_add,map_add,map_add,body_pair,body_pair]
    · rw [coeff_pair,map_add,map_add,neg_add,map_add,coeff_pair,coeff_pair]
  map_mul' x y := by
    apply ext_pair τ
    · rw [body_pair,body_mul,map_mul,body_mul,body_pair,body_pair]
    · rw [coeff_pair,coeff_mul,map_add,map_mul,map_mul,neg_add,coeff_mul,body_pair,
        coeff_pair,coeff_pair,body_pair,mul_neg,neg_mul]
  commutes' z := by
    rw [← (base τ).commutes,body_base,coeff_base,map_zero,neg_zero,pair_base,AlgHom.commutes]

theorem body_parity (x : Ext τ) : body τ (parity τ x) = τ (body τ x) :=
  body_pair τ _ _

theorem coeff_parity (x : Ext τ) : coeff τ (parity τ x) = -τ (coeff τ x) :=
  coeff_pair τ _ _

theorem parity_base (x : R) : parity τ (base τ x) = base τ (τ x) := by
  apply ext_pair τ
  · rw [body_parity,body_base,body_base]
  · rw [coeff_parity,coeff_base,coeff_base,map_zero,neg_zero]

/-- The new parameter `θ` is odd. -/
theorem parity_gen : parity τ (gen τ) = -gen τ := by
  rw [← pair_gen]
  apply ext_pair τ
  · rw [body_parity,map_neg,body_pair,map_zero,neg_zero]
  · rw [coeff_parity,map_neg,coeff_pair,map_one]

theorem parity_invol (ht : Function.Involutive τ) : Function.Involutive (parity τ) := by
  intro x
  apply ext_pair τ
  · rw [body_parity,body_parity,ht]
  · rw [coeff_parity,coeff_parity,map_neg,neg_neg,ht]

theorem body_eigen {p : ℕ} {x : Ext τ} (h : eigen (parity τ) p x) :
    eigen τ p (body τ x) := by
  unfold eigen at *
  rw [← body_parity,h,map_smul]

theorem coeff_eigen {p : ℕ} {x : Ext τ} (h : eigen (parity τ) p x) :
    eigen τ (p+1) (coeff τ x) := by
  unfold eigen at *
  rw [pow_succ,mul_neg_one,neg_smul,← map_smul,← h,coeff_parity,neg_neg]

theorem cross_coeff (hs : GradedCommutes (eigen τ)) {p q : ℕ} {x y : Ext τ}
    (hx : eigen (parity τ) p x) (hy : eigen (parity τ) q y) :
    body τ x * coeff τ y = interchange p q • (coeff τ y * τ (body τ x)) := by
  have ha := body_eigen τ hx
  rw [hs ha (coeff_eigen τ hy),interchange_add,show interchange p 1 = (-1 : ℂ)^p by rw [interchange,mul_one],mul_smul]
  unfold eigen at ha
  rw [ha,mul_smul_comm]

/-- Homogeneous elements of `R[θ]` commute up to the sign for their parities, if those of `R` do. -/
theorem parity_graded (hs : GradedCommutes (eigen τ)) : GradedCommutes (eigen (parity τ)) := by
  intro p q x y hx hy
  apply ext_pair τ
  · rw [body_mul,map_smul,body_mul,hs (body_eigen τ hx) (body_eigen τ hy)]
  · rw [coeff_mul,map_smul,coeff_mul,smul_add,cross_coeff τ hs hx hy,
      cross_coeff τ hs hy hx,smul_smul,show interchange q p = interchange p q by
        rw [interchange,interchange,mul_comm],interchange_sq,one_smul,add_comm]

end HTProof.Pairing.OddExtension
end

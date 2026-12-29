module

public import HTProof.Fields.EtaField
public import HTProof.Fields.OddParity
public import HTProof.Fields.ThetaDegree

/-!
# Parameters with one more odd parameter

Layer F, for statement D1 of `SPEC.md`: the algebra of the parameters. Let `P` be an algebra `R` of
parameters with the nilpotent ideal `I`. Then `P.extend` is the algebra `R[θ]` with the ideal of the
elements `a + b θ` with `a` in `I` and any `b`. If `I^n = 0`, the power of this ideal with the
exponent `n+1` is zero (`extended_nil`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open OddExtension
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

namespace OddExtension

variable (τ : R →ₐ[ℂ] R) (I : Ideal R)

/-- The ideal of the elements `a + b θ` with `a` in `I`. -/
def extendedIdeal : Ideal (Ext τ) where
  carrier := {x | body τ x ∈ I}
  zero_mem' := by change body τ 0 ∈ I; rw [map_zero]; exact zero_mem _
  add_mem' := by
    intro x y hx hy
    change body τ (x+y) ∈ I
    rw [map_add]
    exact add_mem hx hy
  smul_mem' := by
    intro x y hy
    change body τ (x*y) ∈ I
    rw [body_mul]
    exact Ideal.mul_mem_left _ _ hy

theorem sum_parts (ht : Function.Involutive τ) (x : R) :
    eigen τ 0 (x + τ x) ∧ eigen τ 1 (x - τ x) := by
  unfold eigen
  rw [map_add,map_sub,ht,pow_zero,pow_one,one_smul,neg_one_smul,neg_sub,add_comm]
  exact ⟨rfl,rfl⟩

theorem right_mem (ht : Function.Involutive τ) (hs : GradedCommutes (eigen τ))
    (hi : ∀ x ∈ I, τ x ∈ I) (a b : R) (ha : a ∈ I) : a*b ∈ I := by
  have half (x : R) (hx : x+x ∈ I) : x ∈ I := by
    have h := Ideal.mul_mem_left I (algebraMap ℂ R (2 : ℂ)⁻¹) hx
    rwa [← Algebra.smul_def,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
  have part {p : ℕ} {x : R} (hx : eigen τ p x) (hm : x ∈ I) : x*b ∈ I := by
    have h {q : ℕ} {y : R} (hy : eigen τ q y) : x*y ∈ I := by
      rw [hs hx hy,Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hm)
    apply half
    have hh := add_mem (h (sum_parts τ ht b).1) (h (sum_parts τ ht b).2)
    rwa [← mul_add,add_add_sub_cancel,mul_add] at hh
  apply half
  have hh := add_mem (part (sum_parts τ ht a).1 (add_mem ha (hi a ha)))
    (part (sum_parts τ ht a).2 (sub_mem ha (hi a ha)))
  rwa [← add_mul,add_add_sub_cancel,add_mul] at hh

variable (ht : Function.Involutive τ) (hs : GradedCommutes (eigen τ))
include ht hs

/-- The powers of this ideal: `a` is in `I^(n+1)` and `b` in `I^n`. -/
theorem ideal_power (hi : ∀ x ∈ I, τ x ∈ I) (n : ℕ) :
    ∀ x ∈ (extendedIdeal τ I)^(n+1), body τ x ∈ I^(n+1) ∧ coeff τ x ∈ I^n := by
  induction n with
  | zero =>
    simp only [zero_add,Submodule.pow_one,Submodule.pow_zero,Ideal.one_eq_top]
    exact fun x hx => ⟨hx,Submodule.mem_top⟩
  | succ n ih =>
    rw [Submodule.pow_succ (extendedIdeal τ I),Submodule.pow_succ I]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨h₁,h₂⟩ := ih a ha
      change body τ b ∈ I at hb
      rw [body_mul,coeff_mul]
      refine ⟨Ideal.mul_mem_mul h₁ hb,add_mem ?_ ?_⟩
      · exact right_mem τ _ ht hs (map_ideal_power τ hi _) _ _ h₁
      · rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul h₂ (hi _ hb)
    · intro a b ha hb
      rw [map_add,map_add]
      exact ⟨add_mem ha.1 hb.1,add_mem ha.2 hb.2⟩

/-- This ideal is nilpotent if `I` is. -/
theorem extended_nil (hi : ∀ x ∈ I, τ x ∈ I) {n : ℕ} (hn : I^n = ⊥) :
    (extendedIdeal τ I)^(n+1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨ha,hb⟩ := ideal_power τ I ht hs hi n x hx
  have ha' : body τ x ∈ I^n := Ideal.pow_le_pow_right (Nat.le_succ n) ha
  rw [hn,Ideal.mem_bot] at ha' hb
  rw [Ideal.mem_bot]
  apply ext_pair τ <;> rw [map_zero] <;> assumption

end OddExtension

/-- **The parameters with one more odd parameter `θ`.** -/
def Parameters.extend (P : Parameters R) : Parameters (Ext P.parity) where
  parity := OddExtension.parity P.parity
  invol := parity_invol P.parity P.invol
  graded := parity_graded P.parity P.graded
  ideal := extendedIdeal P.parity P.ideal
  stable x hx := by
    change body P.parity (OddExtension.parity P.parity x) ∈ P.ideal
    rw [body_parity]
    exact P.stable _ hx
  bound := P.bound+1
  nil := extended_nil P.parity P.ideal P.invol P.graded P.stable P.nil
  hbar := base P.parity P.hbar
  central x := Subtype.ext (OddExtension.central P.parity P.even P.central x.val).eq
  even := by rw [parity_base,P.even]

end HTProof.Pairing
end

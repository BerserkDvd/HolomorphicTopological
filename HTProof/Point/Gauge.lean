module

public import HTProof.Point.Master

/-!
# Gauge fixing

The case `H = T = 0`, fields and antifields at a point. An odd polynomial `Ψ` in the fields, the
gauge fermion, defines the surface `φ*_a = ∂Ψ/∂φ^a`. The restriction to it is an algebra map
`gaugeFix Ψ` to the polynomials in the fields. On this surface the operator
`ħ e^(-S/ħ) Δ e^(S/ħ)` is a sum of total derivatives with the weight `e^(S/ħ)`
(`gaugeFix_twisted`). A change of `Ψ` in the direction `Φ` acts on the integrand `e^(S/ħ) x` as
`-ħ⁻¹` times the operator applied to `Φ x`, up to the operator applied to `x` (`twisted_fermion`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Point

open Pairing.Operator
open scoped Classical

theorem cov_mul_homogeneous {ι : Type} {odd : ι → Bool} (ħ : ℂ) {S : Poly odd}
    (hS : Homogeneous odd 0 S) (i : ι) {k : ℕ} {y : Poly odd} (hy : Homogeneous odd k y)
    (x : Poly odd) : cov ħ S i (y * x) =
      pd odd i y * x + (-1 : ℂ) ^ (par odd i * k) • (y * cov ħ S i x) := by
  have hi := pd_homogeneous i hS
  rw [zero_add] at hi
  rw [cov_apply, cov_apply, pd_mul_homogeneous i hy, ← mul_assoc, homogeneous_commute hi hy,
    mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_comm ħ⁻¹, add_assoc]

variable {κ : Type} {o : κ → Bool}

/-- The values of the fields and of the antifields on the surface `φ*_a = ∂Ψ/∂φ^a`. -/
def surface (Ψ : Poly o) : κ ⊕ κ → Poly o := Sum.elim (var o) fun a => pd o a Ψ

variable {Ψ : Poly o}

theorem surface_homogeneous (hΨ : Homogeneous o 1 Ψ) (i : κ ⊕ κ) :
    Homogeneous o (par (withAnti o) i) (surface Ψ i) := by
  cases i with
  | inl a => exact homogeneous_var o a
  | inr a =>
    refine (pd_homogeneous a hΨ).congr ?_
    change (-1 : ℂ) ^ (1 + (o a).toNat) = (-1) ^ (!o a).toNat
    cases o a <;> simp

/-- The restriction to the surface `φ*_a = ∂Ψ/∂φ^a`. -/
def gaugeFix (hΨ : Homogeneous o 1 Ψ) : Full o →ₐ[ℂ] Poly o :=
  subst (surface Ψ) (surface_homogeneous hΨ)

variable (hΨ : Homogeneous o 1 Ψ)

theorem gaugeFix_field (a : κ) : gaugeFix hΨ (var _ (.inl a)) = var o a := subst_var _ _ _

theorem gaugeFix_anti (a : κ) : gaugeFix hΨ (var _ (.inr a)) = pd o a Ψ := subst_var _ _ _

theorem gaugeFix_homogeneous {k : ℕ} {x : Full o} (hx : Homogeneous (withAnti o) k x) :
    Homogeneous o k (gaugeFix hΨ x) := subst_homogeneous _ _ hx

variable [Fintype κ]

/-- The chain rule on the surface. -/
theorem pd_gaugeFix (a : κ) (x : Full o) : pd o a (gaugeFix hΨ x) =
    gaugeFix hΨ (pd (withAnti o) (.inl a) x) +
      ∑ b, pd o a (pd o b Ψ) * gaugeFix hΨ (pd (withAnti o) (.inr b) x) := by
  rw [gaugeFix, pd_subst, Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_eq_single a]
  · change pd o a (var o a) * _ = _
    rw [pd_var, ite_eq_left rfl, one_mul]
  · intro b _ hb
    change pd o a (var o b) * _ = _
    rw [pd_var, ite_eq_right hb, zero_mul]
  · exact fun h => absurd (Finset.mem_univ a) h

theorem cov_gaugeFix (ħ : ℂ) (S : Full o) (a : κ) (x : Full o) :
    cov ħ (gaugeFix hΨ S) a (gaugeFix hΨ x) = gaugeFix hΨ (cov ħ S (.inl a) x) +
      ∑ b, pd o a (pd o b Ψ) * gaugeFix hΨ (cov ħ S (.inr b) x) := by
  simp only [cov_apply, pd_gaugeFix, map_add, map_smul, map_mul, mul_add, add_mul, smul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, mul_assoc]
  abel

/-- **On the surface the operator is a sum of total derivatives.** -/
theorem gaugeFix_twisted (ħ : ℂ) {S : Full o} (hS : Homogeneous (withAnti o) 0 S) (x : Full o) :
    gaugeFix hΨ (twisted ħ S x) = ħ • ∑ a, (-1 : ℂ) ^ par o a •
      cov ħ (gaugeFix hΨ S) a (gaugeFix hΨ (cov ħ S (.inr a) x)) := by
  have h : ∑ a, ∑ b, (-1 : ℂ) ^ par o a • (pd o a (pd o b Ψ) *
      gaugeFix hΨ (cov ħ S (.inr b) (cov ħ S (.inr a) x))) = 0 := by
    refine sum_antisymm _ fun a b => ?_
    rw [cov_comm ħ hS (.inr b) (.inr a), pd_comm o a b, map_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, ← neg_smul]
    congr 1
    change (-1 : ℂ) ^ (o a).toNat * (-1) ^ ((o a).toNat * (o b).toNat) *
      (-1) ^ ((!o b).toNat * (!o a).toNat) = -(-1) ^ (o b).toNat
    cases o a <;> cases o b <;> simp
  rw [twisted_cov, map_smul, map_sum]
  congr 1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, cov_gaugeFix, smul_add, Finset.smul_sum]
  abel

/-- A linear map which vanishes on the total derivatives with the weight `e^(s/ħ)`, that is, an
integral over the fields. -/
def KillsDerivatives {M : Type*} [AddCommGroup M] [Module ℂ M] (ħ : ℂ) (s : Poly o)
    (J : Poly o →ₗ[ℂ] M) : Prop := ∀ a x, J (cov ħ s a x) = 0

/-- **Total derivatives.** An integral over the surface vanishes on the image of the
operator `ħ e^(-S/ħ) Δ e^(S/ħ)`. -/
theorem KillsDerivatives.twisted {M : Type*} [AddCommGroup M] [Module ℂ M] {ħ : ℂ} {S : Full o}
    (hS : Homogeneous (withAnti o) 0 S) {J : Poly o →ₗ[ℂ] M}
    (hJ : KillsDerivatives ħ (gaugeFix hΨ S) J) (x : Full o) :
    J (gaugeFix hΨ (Point.twisted ħ S x)) = 0 := by
  rw [gaugeFix_twisted hΨ ħ hS, map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  exact fun a _ => by rw [map_smul, hJ, smul_zero]

/-- A polynomial in the fields as a polynomial in the fields and the antifields. -/
def ofFields (o : κ → Bool) : Poly o →ₐ[ℂ] Full o := rename Sum.inl (withAnti_inl o)

omit [Fintype κ] in
theorem ofFields_homogeneous {k : ℕ} {x : Poly o} (hx : Homogeneous o k x) :
    Homogeneous (withAnti o) k (ofFields o x) := rename_homogeneous _ _ hx

omit [Fintype κ] in
theorem gaugeFix_ofFields (x : Poly o) : gaugeFix hΨ (ofFields o x) = x :=
  algHom_ext (f := (gaugeFix hΨ).comp (ofFields o)) (g := AlgHom.id ℂ _) (fun a => by
    rw [AlgHom.comp_apply, ofFields, rename_var, gaugeFix_field, AlgHom.id_apply]) x

theorem pd_ofFields (a : κ) (x : Poly o) :
    pd (withAnti o) (.inl a) (ofFields o x) = ofFields o (pd o a x) :=
  pd_rename _ _ Sum.inl_injective a x

theorem pd_anti_ofFields (a : κ) (x : Poly o) :
    pd (withAnti o) (.inr a) (ofFields o x) = 0 :=
  pd_rename_of_notMem _ _ (by simp) x

/-- The change of `e^(S/ħ) x` on the surface, divided by `e^(S/ħ)`, when the gauge fermion changes
in the direction `Φ`. -/
def vary (ħ : ℂ) (S : Full o) (Φ : Poly o) : Full o →ₗ[ℂ] Full o :=
  ∑ a, LinearMap.mulLeft ℂ (ofFields o (pd o a Φ)) ∘ₗ cov ħ S (.inr a)

theorem vary_apply (ħ : ℂ) (S : Full o) (Φ : Poly o) (x : Full o) :
    vary ħ S Φ x = ∑ a, ofFields o (pd o a Φ) * cov ħ S (.inr a) x := by
  simp [vary]

/-- **A change of the gauge fermion is `-ħ⁻¹` times the operator applied to `Φ x`**, up to the
operator applied to `x`. -/
theorem twisted_fermion (ħ : ℂ) {S : Full o} (hS : Homogeneous (withAnti o) 0 S) {Φ : Poly o}
    (hΦ : Homogeneous o 1 Φ) (x : Full o) : twisted ħ S (ofFields o Φ * x) =
      -(ofFields o Φ * twisted ħ S x) - ħ • vary ħ S Φ x := by
  have hF := ofFields_homogeneous hΦ
  have h (a : κ) : (-1 : ℂ) ^ par o a •
      cov ħ S (.inl a) (cov ħ S (.inr a) (ofFields o Φ * x)) =
        -((-1 : ℂ) ^ par o a • (ofFields o Φ * cov ħ S (.inl a) (cov ħ S (.inr a) x))) -
          ofFields o (pd o a Φ) * cov ħ S (.inr a) x := by
    rw [cov_mul_homogeneous ħ hS (.inr a) hF, pd_anti_ofFields, zero_mul, zero_add, map_smul,
      cov_mul_homogeneous ħ hS (.inl a) hF, pd_ofFields, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul]
    have e₁ : (-1 : ℂ) ^ par o a * (-1) ^ (par (withAnti o) (.inr a) * 1) = -1 := by
      rw [← pow_add, mul_one, add_comm, par_anti, pow_one]
    have e₂ : (-1 : ℂ) * (-1) ^ (par (withAnti o) (.inl a) * 1) = -(-1) ^ par o a := by
      rw [mul_one]
      change -1 * (-1 : ℂ) ^ par o a = _
      ring
    rw [e₁, e₂]
    module
  rw [twisted_cov, twisted_cov, vary_apply, Finset.sum_congr rfl fun a _ => h a,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_smul_comm, Finset.mul_sum, smul_sub,
    smul_neg]
  simp only [mul_smul_comm]

end HTProof.Point
end

module

public import HTProof.Examples.ChiralDefect
public import HTProof.Examples.LevelInterface.Levels
public import HTProof.Fields.FiniteCoupling

/-!
# Chiral matter on a surface, coupled to a gauge field of the bulk

Layer D, for statements D9, D13 and D21 of `SPEC.md`. The bulk is `ℂ^(1+r) × ℝ^s` with the fields of
a gauge theory with matter (`GaugeTheory.lean`). On a surface `ℂ` in it there are chiral fields
`Y^j` and their momenta `b_j`, coupled to the gauge field by a linear map `ρ` from the Lie algebra
to the even matrices, with the density `E = (-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j` (`chiralData`).

This file contains what `GaugeInterface.lean` and `SourcedLevel.lean` have in common. In the first
the Chern–Simons level is different on the two sides of the surface, in the second it depends on the
position in any normal directions. In both cases the equation on the surface is

  `[𝒬 E] ⊗ x² + ½ ∑_(p,q) [∂c^p c^q] ⊗ T(b_p, b_q) = 0`,

where `T` is a symmetric bilinear map from the Lie algebra to the parameters. It is the sum of the
anomaly of the chiral fields at one loop and of the change of the level, because the restriction of
the Chern–Simons term to the surface is a combination of the classes `[∂c^p c^q]`
(`restrict_chernSimons`). These classes are linearly independent, up to the symmetry
(`levelClass_zero`). So the equation holds if and only if `T = 0`, and `x² = 0` or `ρ` is a
representation (`anomaly_zero_iff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.ChiralSurface

open Operator TensorProduct Defect.Intrinsic
open LevelInterface (IsLevel)
open scoped Classical

variable {α β κ R : Type} {r s : ℕ}

variable (α β r s) in
/-- The free fields of the bulk `ℂ^(1+r) × ℝ^s`: the gauge field `c^a`, the matter fields `X^i`, and
their momenta. -/
abbrev bulk : PairingData ((α ⊕ β) ⊕ (α ⊕ β)) (1+r) (0+s) :=
  cotangent (1+r) (0+s) (GaugeTheory.parity α β)

variable [Fintype α] [Fintype β] [Fintype κ] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (b : Module.Basis α ℂ L) {K : LinearMap.BilinForm ℂ L} {o : κ → Bool}

section Classes

variable (β r) in
/-- The gauge field, as a letter on the defect. -/
abbrev gauge (a : α) : Jet ((α ⊕ β) ⊕ (α ⊕ β)) r := (.inl (.inl a), 0)

variable (β r s o) in
/-- The operators `∂c^p c^q` on the defect. -/
abbrev levelWord (p q : α) : Alg (line (bulk α β r s) o).odd 1 :=
  (derivatives _ 1).D 0 (ChiralDefect.ghost (bulk α β r s) o (gauge β r) p) *
    ChiralDefect.ghost (bulk α β r s) o (gauge β r) q

variable (β r s o) in
/-- The classes `[∂c^p c^q]` on the defect. -/
abbrev levelClass (p q : α) : In (line (bulk α β r s) o).odd 1 :=
  (line (bulk α β r s) o).localClass (levelWord β r s o p q)

omit [Fintype α] [Fintype β] [Fintype κ] in
/-- The operators `∂c^p c^q` contain no momenta. -/
theorem levelWord_base (p q : α) :
    levelWord β r s o p q ∈ defectBase (bulk α β r s) o (Set.range Sum.inl) := by
  refine mul_mem ?_ (defectBase_bulk (B := Set.range Sum.inl) (gauge β r q) ⟨.inl q, rfl⟩ 0)
  rw [ChiralDefect.ghost, step]
  exact defectBase_bulk (B := Set.range Sum.inl) (gauge β r p) ⟨.inl p, rfl⟩ _

omit [Fintype β] [Fintype κ] in
/-- The restriction of the Chern–Simons term `½ K(c, ∂c)` to the defect has the class
`-½ ∑ K(b_p, b_q) [∂c^p c^q]`. -/
theorem restrict_chernSimons (hK : IsLevel K) : (line (bulk α β r s) o).localClass
    (restrictOp (bulk α β r s) (cotangent 1 0 o)
      (GaugeTheory.chernSimons b K (Fin.castAdd r 0))) =
        -((2 : ℂ)⁻¹ • ∑ p, ∑ q, K (b p) (b q) • levelClass β r s o p q) := by
  let c := ChiralDefect.ghost (h := 1) (bulk α β r s) o (gauge β r)
  have h1 (a : α) : restrictOp (bulk α β r s) (cotangent 1 0 o) (GaugeTheory.ghost a) = c a :=
    restrictOp_jet _ _ _ _
  have h2 (a : α) : restrictOp (bulk α β r s) (cotangent 1 0 o)
      ((derivatives _ (1+r)).D (Fin.castAdd r 0) (GaugeTheory.ghost a)) =
        (derivatives _ 1).D 0 (c a) :=
    (restrictOp_derivative _ _ _ _).trans (congrArg _ (h1 a))
  have h3 (p q : α) : c p * (derivatives _ 1).D 0 (c q) = -((derivatives _ 1).D 0 (c q) * c p) :=
    (GaugeTheory.anticommute (ChiralDefect.ghost_odd rfl)
      ((ChiralDefect.ghost_odd rfl).derivative 0)).trans (neg_one_smul ℂ _)
  rw [GaugeTheory.chernSimons]
  simp only [map_smul, map_sum, map_mul, h1, h2, h3]
  rw [← smul_neg, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_neg, smul_neg, hK.symm]

variable [Ring R] [Algebra ℂ R]

omit [Fintype β] [Fintype κ] in
/-- The classes `[∂c^p c^q]` are linearly independent, up to the symmetry in `p` and `q`. -/
theorem levelClass_zero {C : α → α → R} (hC : ∀ p q, C p q = C q p)
    (h0 : ∑ p, ∑ q, levelClass β r s o p q ⊗ₜ[ℂ] C p q = 0) (p q : α) : C p q = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f => ?_
  have h1 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h0
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h1
  exact HolomorphicGauge.symmetric_class (line (bulk α β r s) o) (c := fun a => .inl (gauge β r a))
    (fun a a' h => by simpa using h) (fun _ => rfl) (fun p q => by rw [hC]) h1 p q

omit [Fintype β] [Fintype κ] in
/-- A sum of the classes `[∂c^p c^q]` with two kinds of coefficients. -/
theorem sum_levelClass (a l : α → α → ℂ) (u v : R) :
    ∑ p, ∑ q, levelClass β r s o p q ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • (a p q • u - l p q • v)) =
      (2 : ℂ)⁻¹ • ((∑ p, ∑ q, a p q • levelClass β r s o p q) ⊗ₜ[ℂ] u -
        (∑ p, ∑ q, l p q • levelClass β r s o p q) ⊗ₜ[ℂ] v) := by
  simp only [sum_tmul, ← smul_tmul', tmul_smul, tmul_sub, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum]

end Classes

section Matter

variable (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hρ : ∀ y i j, ρ y i j ≠ 0 → o i = o j)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)

variable (β r s) in
/-- The data of the density `(-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j` on the defect. -/
abbrev chiralData : DefectData (bulk α β r s) o (Set.range Sum.inl) :=
  ChiralDefect.data (g := gauge β r) (N := fun a => ρ (b a)) (fun _ => rfl)
    (fun a => ⟨.inl a, rfl⟩) (fun a => hρ (b a)) (zero_mem _) Homogeneous.zero

variable (β r s) in
/-- **The coupling of the chiral matter**, `(-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j ⊗ x`. -/
abbrev chiralCoupling : FiniteCoupling (bulk α β r s) (cotangent 1 0 o) P :=
  .ofSmall ((line (bulk α β r s) o).coupling P ((chiralData β r s b ρ hρ).density_parity one_pos)
    hx hx')

/-- **The equation on the surface.** Let `F` be a density of the bulk whose charge acts on the
ghosts by `𝒬 c = ½ [c, c]`. For a symmetric bilinear map `T` from `L` to the parameters the sum of
`[𝒬 E] ⊗ z` and of `½ ∑ [∂c^p c^q] ⊗ T(b_p, b_q)` is zero if and only if `T = 0`, and `z = 0` or `ρ`
is a representation. -/
theorem anomaly_zero_iff {F : Alg (bulk α β r s).odd (1+r)}
    (hg : ChiralDefect.GaugeField (bulk α β r s) F b (gauge β r)) (hc : 0 < r+s)
    (hF : Homogeneous (bulk α β r s).odd (1+r+(0+s)) F) {z : R} (T : L →ₗ[ℂ] L →ₗ[ℂ] R)
    (hT : ∀ p q, T (b p) (b q) = T (b q) (b p)) :
    (line (bulk α β r s) o).localClass ((chiralData β r s b ρ hρ).charge hc hF
      (chiralData β r s b ρ hρ).density) ⊗ₜ[ℂ] z +
        ∑ p, ∑ q, levelClass β r s o p q ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • T (b p) (b q)) = 0 ↔
    (z = 0 ∨ ∀ y y', ρ ⁅y, y'⁆ = ρ y * ρ y' - ρ y' * ρ y) ∧ T = 0 := by
  let E := chiralData β r s b ρ hρ
  -- the characteristics are closed if and only if `ρ` is a representation
  have hr : (∀ i, E.charge hc hF (E.R i) = 0) ↔ ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y :=
    ChiralDefect.current_closed_iff (B := Set.range Sum.inl) hg ρ (fun a => ⟨.inl a, rfl⟩) hρ
      (zero_mem _) Homogeneous.zero hc hF
  have h0 (h : z = 0 ∨ ∀ i, E.charge hc hF (E.R i) = 0) :
      (line (bulk α β r s) o).localClass (E.charge hc hF E.density) ⊗ₜ[ℂ] z = 0 := by
    rcases h with h | h
    · rw [h, tmul_zero]
    · rw [(E.class_zero_iff hc hF).mpr ⟨h, by
        rw [show E.U = 0 from rfl, map_zero, map_zero]⟩, zero_tmul]
  rw [← hr]
  constructor
  · intro h
    have h1 := E.charge_zero_of_sum hc hF (y := fun a : α × α => levelWord β r s o a.1 a.2)
      (c := fun a => (2 : ℂ)⁻¹ • T (b a.1) (b a.2)) (fun a => levelWord_base a.1 a.2)
        (by rw [Fintype.sum_prod_type]; exact h)
    have h2 := levelClass_zero (C := fun p q => (2 : ℂ)⁻¹ • T (b p) (b q))
      (fun p q => by rw [hT]) ((zero_add _).symm.trans ((congrArg (· + _) (h0 h1).symm).trans h))
    exact ⟨h1, b.ext fun p => b.ext fun q => (smul_eq_zero.mp (h2 p q)).resolve_left (by norm_num)⟩
  · rintro ⟨h1, rfl⟩
    refine (congrArg₂ (· + ·) (h0 h1) (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero
      fun q _ => ?_)).trans (add_zero _)
    exact (congrArg (_ ⊗ₜ[ℂ] ·) (smul_zero _)).trans (tmul_zero _ _)

end Matter

end HTProof.Pairing.Examples.ChiralSurface
end

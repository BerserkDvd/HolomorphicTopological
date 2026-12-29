module

public import HTProof.Defect.Background
public import HTProof.Examples.HolomorphicGaugeExact
public import HTProof.Examples.LevelInterface.Levels

/-!
# Chiral matter on a surface, and the level as a background

Layer D, for statement D21 of `SPEC.md`. The bulk is `ℂ^(1+r) × ℝ^s` with `r+s ≥ 1`, and the defect
is the surface `ℂ` on which all coordinates except the first one vanish. Let `L` be a
finite-dimensional complex Lie algebra with a basis `b_a`, and `V` a finite-dimensional
representation. In the bulk there is the gauge theory with the density

  `F = ½ b[c, c] + b[c, X] + W`   (`GaugeTheory.density`)

with matter `X` in `V` and a density `W` without momenta. It is assumed that `F` defines a theory.
On the defect there are chiral fields `Y^j` with the parities `o j` and their momenta `b_j`, with
the density

  `E = (-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j`   (`SourcedLevel.chiralData`)

for a linear map `ρ` from `L` to the even matrices. (So `b_a`, `b_p`, `b_q` are vectors of `L`, `b`
is the momentum of the fields in the bulk, and `b_i`, `b_j` are fields on the defect.) Let `x` be a
small even parameter. For the couplings `F ⊗ x` and `E ⊗ x` the vector field on the defect contains
the anomaly at one loop

  `-½ ∑ Str(ρ(b_p) ρ(b_q)) [∂c^p c^q] ⊗ ħ x²`

(`chiralDefect_eta`). Here `Str` is the trace over the even fields minus the trace over the odd
ones, and `∂` is the derivative along the defect. So `F` and `E` alone do not define a theory if the
form `Str(ρ(y) ρ(z))` is not zero (`chiralDefect_iff`).

**The level as a background.** Let `K` be a symmetric invariant form on `L`. The restriction of the
Chern–Simons term `½ K(c, ∂c)` to the defect has the class `-½ ∑ K(b_p, b_q) [∂c^p c^q]`
(`SourcedLevel.restrict_chernSimons`), and

  `𝒬 (½ K(c, ∂c)) = -∂ K(c, [c, c]) / 12`,   `𝒬 K(c, [c, c]) = 0`

(`SourcedLevel.descent`). So as in `Fields/SourcedMomentum.lean` we add to `F` the terms

  `e_∅ (½ K(c, ∂c) - ∂f_{0}) - e_{0} K(c, [c, c]) / 12`

with two more fields `f_∅` and `f_{0}` and their momenta, the backgrounds `e_∅` and `e_{0}`. This is
again a theory in the bulk (`SourcedLevel.consistent`). The coupling on the defect is now
`E ⊗ x + f_∅ ⊗ k`. The second term is the source of `e_∅`, with an even parameter `k` which need not
be small.

**Result.** These couplings define a theory with a defect (`Defect.Solution`) if and only if

* `x² = 0`, or `ρ` is a representation of `L`, and
* `K(y, z) x k = (-1)^(r+s) Str(ρ(y) ρ(z)) ħ x²` for all `y` and `z` in `L`

(`SourcedLevel.solution_iff`). By the second condition the term of the source cancels the anomaly of
the chiral matter. The matter in the bulk does not contribute to it, and neither do terms without
momenta which are added to the bulk with an independent coefficient, for example a Chern–Simons term
with a constant level (`SourcedLevel.solution_add_iff`). For `k = ħ x` and all
parameters the condition is that `ρ` is a representation and that `K` is the form
`(-1)^(r+s) Str(ρ(y) ρ(z))` (`SourcedLevel.solution_level`). Let `L = gl_n` and
`K = m tr(y z) + l tr(y) tr(z)`, where `l = 0` is assumed if `n = 1`. For `N₀` even and `N₁` odd
fields in `ℂ^n` the condition is

  `m = (-1)^(r+s) (N₀ - N₁)` and `l = 0`

(`SourcedLevel.solution_gl`).

**The bulk.** For `s ≥ 1` the density `F` defines a theory if and only if `𝒬 W` is a total
derivative, up to a constant (`gauge_iff`). For `s = 0` there is one more condition, because there
can be an anomaly at one loop in the bulk (`holomorphicGauge_exact`). Let `(r,s) = (1,0)`, so that
the bulk is `ℂ²`, and let `W = 0`. Then `F` defines a theory if `L` has a nondegenerate symmetric
invariant form and `Tr_V(y³) = 0` for all `y` in `L`, for example if `V = 0`
(`SourcedLevel.consistent_matter`). For this bulk with an additional Chern–Simons term
`½ K₁(c, ∂c) ⊗ k₁` the result is `SourcedLevel.solution_pole`.

**Interpretation.** In a graph `e_∅` is replaced by the propagator which joins it to the source,
integrated over the defect. This is `(-1)^(r+s-1) k ω`, where `ω` is the propagator of the normal
directions, integrated over all times. For the effective action of the couplings `e_∅ O_∅` and
`f_∅ ⊗ k` alone this is proved in `Fields/SourcedAction.lean` (`Source.regulated_source`). It does
not depend on the position along the defect, so the terms with `f_{0}` and `e_{0}` do not
contribute. What remains is the Chern–Simons term `½ K(c, ∂c)` with the coefficient
`(-1)^(r+s-1) x k ω`. By the second condition its level is `-Str(ρ ρ) ħ x² ω` in every codimension.

* For `(r,s) = (0,1)` the form `ω` is `-½ sign u` (`normalForm_wall`). So the level jumps at an
  interface. For couplings which are different on the two sides see `GaugeInterface.lean`.
* For `(r,s) = (1,0)` it is `-1/z` (`normalForm_pole`), where `z` is the coordinate normal to the
  defect. Let `w` be the coordinate along the defect, and let `K₁` and `K` be multiples of one
  nondegenerate form. Then the bulk of `solution_pole` with `V = 0` is four-dimensional
  Chern–Simons theory on `ℂ_w × ℂ_z` with a one-form `(a + a'/z) dz`, and the chiral matter is at
  the pole. This theory is written here as a holomorphic gauge theory: `c` contains the ghost and
  the components `A_w̄` and `A_z̄` of the connection, `b` is a multiple of `(a + a'/z) A_w`, and the
  Chern–Simons terms with the derivative in `w` are interactions.
* For `(r,s) = (1,1)` it is a one-form on `ℂ × ℝ` (`normalForm_monopole`). The two-form `dz ω` is
  closed outside of the origin, with a nonzero integral over the spheres around the origin, like the
  field strength of a magnetic monopole.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator TensorProduct Defect.Intrinsic
open ChiralDefect (superForm)
open LevelInterface (IsLevel)
open scoped Classical

namespace SourcedLevel

variable {α β κ R : Type} {r s : ℕ}

variable (α β r s) in
/-- The free fields of the bulk `ℂ^(1+r) × ℝ^s`: the gauge field `c^a`, the matter fields `X^i`, and
their momenta. -/
abbrev bulk : PairingData ((α ⊕ β) ⊕ (α ⊕ β)) (1+r) (0+s) :=
  cotangent (1+r) (0+s) (GaugeTheory.parity α β)

variable (α β r s) in
/-- The pairing of the fields of the bulk with the backgrounds is graded symmetric. -/
theorem compatible : (sourced Unit (bulk α β r s)).fields.Compatible :=
  sourced_compatible (cotangent_compatible _ _ _)

variable [Fintype α] [Fintype β] [Fintype κ] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) {W : Alg (cotangentOdd (1+r) (0+s) (GaugeTheory.parity α β)) (1+r)}
  {K : LinearMap.BilinForm ℂ L} {o : κ → Bool}

section Descent

variable (K) in
/-- The operators which are multiplied by the backgrounds `e_I`: the Chern–Simons term
`½ K(c, ∂c)`, with the derivative along the defect, for `I = ∅`, and `-K(c, [c, c]) / 12` for
`I = {0}`. -/
def levelOperator (I : Finset (Fin 1)) : Alg (bulk α β r s).odd (1+r) :=
  if I = ∅ then GaugeTheory.chernSimons b K (Fin.castAdd r 0) else GaugeTheory.cubic b K

/-- **The descent of the Chern–Simons term**: `𝒬 (½ K(c, ∂c)) = -∂ K(c, [c, c]) / 12` and
`𝒬 K(c, [c, c]) = 0`. The derivative is along the defect. The operators are `½ K(c, ∂c)` for
`I = ∅` and `-K(c, [c, c]) / 12` for `I = {0}`. -/
def descent (hW : W ∈ baseJets (1+r) (0+s) (GaugeTheory.parity α β))
    (hp : Homogeneous (bulk α β r s).odd (1+r+(0+s)) W) (hK : IsLevel K) :
    (GaugeTheory.data b e hW hp).Descent :=
  .ofPair (GaugeTheory.chernSimons_base b K _) (GaugeTheory.cubic_base b K)
    (GaugeTheory.chernSimons_even b K _) (GaugeTheory.cubic_odd b K)
    (GaugeTheory.charge_chernSimons e hK.invariant _) (GaugeTheory.charge_cubic e hK.invariant)

variable (W K) in
/-- **The density of the bulk with the level as a background**,
`½ b[c, c] + b[c, X] + W + e_∅ (½ K(c, ∂c) - ∂f_{0}) - e_{0} K(c, [c, c]) / 12`. -/
abbrev density : Alg (sourced Unit (bulk α β r s)).odd (1+r) :=
  sourcedDensity (bulk α β r s) (GaugeTheory.density b e W) fun _ => levelOperator b K

/-- **The bulk with the level as a background is a theory**, if the bulk without it is one. -/
theorem consistent (hW : W ∈ baseJets (1+r) (0+s) (GaugeTheory.parity α β))
    (hF : (bulk α β r s).Consistent (GaugeTheory.density b e W)) (hK : IsLevel K) :
    (sourced Unit (bulk α β r s)).Consistent (density b e W K) := by
  have hp := GaugeTheory.extra_parity b e hF
  have h1 := GaugeTheory.density_data b e hW hp
  rw [density, ← h1]
  rw [← h1] at hF
  exact MomentumData.Descent.consistent (fun _ : Unit => descent b e hW hp hK) hF

end Descent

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

omit [Fintype β] [Fintype κ] in
/-- The term of the source `f_∅ ⊗ k` in the vector field on the defect, without its sign. The sums
are those of `Descent.solution_iff`, over one background and one order of the normal derivatives. -/
theorem source_term (hK : IsLevel K) (x k : R) :
    ∑ _m : Unit, ∑ n ∈ (Finsupp.single (0 : Fin r → ℕ) k).support,
      (line (bulk α β r s) o).localClass (restrictOp _ _ (iterD _ (Fin.append 0 n)
        (levelOperator b K ∅))) ⊗ₜ[ℂ] (x * Finsupp.single (0 : Fin r → ℕ) k n) =
          -((2 : ℂ)⁻¹ • (∑ p, ∑ q, K (b p) (b q) • levelClass β r s o p q) ⊗ₜ[ℂ] (x * k)) := by
  rw [Fintype.sum_unique]
  refine (Finsupp.sum_single_index (h := fun n c => (line (bulk α β r s) o).localClass
    (restrictOp _ _ (iterD _ (Fin.append 0 n) (levelOperator b K ∅))) ⊗ₜ[ℂ] (x * c))
      (by rw [mul_zero, tmul_zero])).trans ?_
  rw [show (Fin.append 0 0 : Fin (1+r) → ℕ) = 0 from Defect.Oriented.append_parts 0, iterD_zero,
    smul_tmul', ← neg_tmul, ← restrict_chernSimons b hK]
  rfl

end Classes

section Solution

variable (hW : W ∈ baseJets (1+r) (0+s) (GaugeTheory.parity α β))
  (hF : (bulk α β r s).Consistent (GaugeTheory.density b e W)) (hK : IsLevel K)
  (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hρ : ∀ y i j, ρ y i j ≠ 0 → o i = o j) (hc : 0 < r+s)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (hk : P.parity k = k)

/-- **The coupling of the bulk**: the density with the level as a background, with the parameter
`x`. -/
abbrev bulkCoupling : (sourced Unit (bulk α β r s)).SpaceAt P (1+r+(0+s)) :=
  (sourced Unit (bulk α β r s)).coupling P (consistent b e hW hF hK).homogeneous hx hx'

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

variable (β r s) in
/-- **The coupling on the defect**, `(-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j ⊗ x + f_∅ ⊗ k`: the chiral
matter, and the source of the background `e_∅` without normal derivatives. -/
abbrev defectCoupling : FiniteCoupling (sourced Unit (bulk α β r s)) (cotangent 1 0 o) P :=
  ((intoSourcedMap Unit (bulk α β r s) (cotangent 1 0 o)).coupling
    (chiralCoupling β r s b ρ hρ hx hx')).add
      (sourceCoupling _ _ P (Defect.Background.plainSources fun _ => k)
        (Defect.Background.plainSources_even fun _ => hk))

/-- The coupling of the bulk is the one of `Defect/Background.lean`. -/
theorem bulkCoupling_eq (hF' : (bulk α β r s).Consistent
    (GaugeTheory.data b e hW (GaugeTheory.extra_parity b e hF)).density) :
    bulkCoupling b e hW hF hK hx hx' =
      Defect.Background.bulk (fun _ : Unit => descent b e hW _ hK) hF' hx hx' :=
  PairingData.coupling_congr _ P (congrArg (fun F => sourcedDensity _ F _)
    (GaugeTheory.density_data b e hW _).symm) _ _ hx hx'

/-- **The equation on the defect.** The couplings define a theory with a defect if and only if the
sum of three terms is zero. They are the classical term `[𝒬 E] ⊗ x²`, the anomaly of the chiral
matter at one loop, and the term of the source. -/
theorem solution_iff_class : HTProof.Defect.Solution (sourced Unit (bulk α β r s))
    (cotangent 1 0 o) one_pos hc (compatible α β r s) P (bulkCoupling b e hW hF hK hx hx')
      (defectCoupling β r s b ρ hρ hx hx' hk) ↔
    (line (bulk α β r s) o).localClass ((chiralData β r s b ρ hρ).charge hc hF.homogeneous
      (chiralData β r s b ρ hρ).density) ⊗ₜ[ℂ] (x * x) +
        ∑ p, ∑ q, levelClass β r s o p q ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • (superForm o ρ (b p) (b q) •
          (-1 : ℂ) ^ (r+s) • (P.hbar * x ^ 2) - K (b p) (b q) • (x * k))) = 0 := by
  let E := chiralData β r s b ρ hρ
  -- the density of the bulk, as a density which is linear in the momenta
  have h0 := GaugeTheory.density_data b e hW (GaugeTheory.extra_parity b e hF)
  have hF' := h0.symm ▸ hF
  have h2 : (bulk α β r s).coupling P hF'.homogeneous hx hx' =
      (bulk α β r s).coupling P hF.homogeneous hx hx' :=
    PairingData.coupling_congr _ P h0 _ _ hx hx'
  -- the vector field of the chiral matter
  have h3 := (congrArg Subtype.val (FiniteCoupling.eta_ofSmall (cotangent_compatible 1 0 o) one_pos
    hc _ _)).trans (chiralDefect_eta (ChiralDefect.gaugeField_gauge b e hW hF)
      (B := Set.range Sum.inl) (fun a => ⟨.inl a, rfl⟩) hρ (zero_mem _) Homogeneous.zero hc hF
        (ChiralDefect.treeCoupled_gauge b e hW hF subset_rfl) P hx hx')
  -- the criterion for a defect with sources
  have h4 := Defect.Background.solution_iff (fun _ : Unit => descent b e hW _ hK) hF' hx hx'
    (cotangent_compatible 1 0 o) one_pos hc (Defect.Background.plainSources fun _ => k)
      (Defect.Background.plainSources_even fun _ => hk)
        (Defect.Background.noMomenta_data E one_pos hx hx')
  have key (Q S X : In (line (bulk α β r s) o).odd 1 ⊗[ℂ] R) :
      (-1 : ℂ) ^ (1+r+(0+s)) • Q - (2 : ℂ)⁻¹ • S + (-1 : ℂ) ^ (1+r+(0+s)) • -((2 : ℂ)⁻¹ • X) = 0 ↔
        Q + (2 : ℂ)⁻¹ • ((-1 : ℂ) ^ (r+s) • S - X) = 0 := by
    refine (Eq.congr_left ?_).trans (smul_eq_zero_iff_right
      (pow_ne_zero (1+r+(0+s)) (neg_ne_zero.mpr (one_ne_zero (α := ℂ)))))
    rw [show 1+r+(0+s) = r+s+1 by omega, pow_succ]
    rcases neg_one_pow_eq_or ℂ (r+s) with h | h <;> rw [h] <;> module
  rw [bulkCoupling_eq b e hW hF hK hx hx' hF', sum_levelClass, tmul_smul]
  refine h4.trans ((Eq.congr_left ?_).trans (key _ _ _))
  rw [h2]
  exact congrArg₂ (fun x y => x + (-1 : ℂ) ^ (1+r+(0+s)) • y) h3 (source_term b hK x k)

/-- **Chiral matter on a surface, and the level.** Let `½ b[c, c] + b[c, X] + W` define a gauge
theory with matter in the bulk `ℂ^(1+r) × ℝ^s`, where `r+s ≥ 1`. Let `K` be a symmetric invariant
form on `L`, and add to the bulk the Chern–Simons term `½ K(c, ∂c)`, with the derivative along the
defect and with a background as its coefficient (`SourcedLevel.density`). Couple the chiral fields
on the surface `ℂ` to the gauge field by a linear map `ρ` from `L` to the even matrices. The density
of the bulk and the coupling of the chiral fields have the small even parameter `x`, and the source
of the background has the even parameter `k`, which need not be small. This is a theory with a
defect if and only if

* `x² = 0` or `ρ` is a representation, and
* `K(y, z) x k = (-1)^(r+s) Str(ρ(y) ρ(z)) ħ x²` for all `y` and `z` in `L`. -/
theorem solution_iff : HTProof.Defect.Solution (sourced Unit (bulk α β r s)) (cotangent 1 0 o)
    one_pos hc (compatible α β r s) P (bulkCoupling b e hW hF hK hx hx')
      (defectCoupling β r s b ρ hρ hx hx' hk) ↔
    (x * x = 0 ∨ ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧
      ∀ y z, K y z • (x * k) = (-1 : ℂ) ^ (r+s) • superForm o ρ y z • (P.hbar * x ^ 2) := by
  let E := chiralData β r s b ρ hρ
  let T : L →ₗ[ℂ] L →ₗ[ℂ] R :=
    (superForm o ρ).compr₂ (.toSpanSingleton ℂ R ((-1 : ℂ) ^ (r+s) • (P.hbar * x ^ 2))) -
      K.compr₂ (.toSpanSingleton ℂ R (x * k))
  have hT (y z : L) : T y z = 0 ↔
      K y z • (x * k) = (-1 : ℂ) ^ (r+s) • superForm o ρ y z • (P.hbar * x ^ 2) := by
    rw [smul_comm, eq_comm (a := K y z • _)]
    exact sub_eq_zero (G := R)
  -- the characteristics are closed if and only if `ρ` is a representation
  have hr : (∀ i, E.charge hc hF.homogeneous (E.R i) = 0) ↔
      ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y :=
    ChiralDefect.current_closed_iff (B := Set.range Sum.inl)
      (ChiralDefect.gaugeField_gauge b e hW hF) ρ (fun a => ⟨.inl a, rfl⟩) hρ (zero_mem _)
        Homogeneous.zero hc hF.homogeneous
  have h0 (h : x * x = 0 ∨ ∀ i, E.charge hc hF.homogeneous (E.R i) = 0) :
      (line (bulk α β r s) o).localClass (E.charge hc hF.homogeneous E.density) ⊗ₜ[ℂ] (x * x) =
        0 := by
    rcases h with h | h
    · rw [h, tmul_zero]
    · rw [(E.class_zero_iff hc hF.homogeneous).mpr ⟨h, by
        rw [show E.U = 0 from rfl, map_zero, map_zero]⟩, zero_tmul]
  rw [solution_iff_class, ← hr]
  simp only [← hT]
  constructor
  · intro h
    have h1 := E.charge_zero_of_sum hc hF.homogeneous
      (y := fun a : α × α => levelWord β r s o a.1 a.2)
        (c := fun a => (2 : ℂ)⁻¹ • T (b a.1) (b a.2)) (fun a => levelWord_base a.1 a.2)
          (by rw [Fintype.sum_prod_type]; exact h)
    have h2 := levelClass_zero (C := fun p q => (2 : ℂ)⁻¹ • T (b p) (b q)) (fun p q => ?_)
      ((zero_add _).symm.trans ((congrArg (· + _) (h0 h1).symm).trans h))
    · have h3 : T = 0 := b.ext fun p => b.ext fun q =>
        (smul_eq_zero.mp (h2 p q)).resolve_left (by norm_num)
      exact ⟨h1, fun y z => LinearMap.congr_fun (LinearMap.congr_fun h3 y) z⟩
    · change (2 : ℂ)⁻¹ • (superForm o ρ (b p) (b q) • (_ : R) - K (b p) (b q) • (x * k)) = _
      rw [hK.symm, ChiralDefect.superForm_apply, ChiralDefect.superTrace_comm (hρ (b p))]
      rfl
  · rintro ⟨h1, h2⟩
    refine (congrArg₂ (· + ·) (h0 h1) (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero
      fun q _ => ?_)).trans (add_zero _)
    exact (congrArg (fun y => _ ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • y)) (h2 (b p) (b q))).trans
      (by rw [smul_zero, tmul_zero])

/-- **A constant level and other terms without momenta** do not change the criterion. Let `O` be a
density without momenta, such that `𝒬 O` is a total derivative, up to a constant, for example a
Chern–Simons term. Then `O ⊗ k'` with a small even parameter `k'` can be added to the coupling of
the bulk, and the condition remains the one of `solution_iff`. -/
theorem solution_add_iff {O : Alg (bulk α β r s).odd (1+r)}
    (hO : O ∈ baseJets (1+r) (0+s) (GaugeTheory.parity α β))
    (hp : Homogeneous (bulk α β r s).odd (1+r+(0+s)) O)
    (hQ : (bulk α β r s).localClass (GaugeTheory.charge b e O) = 0) {k' : R} (hk₁ : k' ∈ P.ideal)
    (hk₂ : P.parity k' = k') : HTProof.Defect.Solution (sourced Unit (bulk α β r s))
      (cotangent 1 0 o) one_pos hc (compatible α β r s) P
        ((intoSourced Unit (bulk α β r s)).space ((bulk α β r s).coupling P hp hk₁ hk₂) +
          bulkCoupling b e hW hF hK hx hx') (defectCoupling β r s b ρ hρ hx hx' hk) ↔
    HTProof.Defect.Solution (sourced Unit (bulk α β r s)) (cotangent 1 0 o) one_pos hc
      (compatible α β r s) P (bulkCoupling b e hW hF hK hx hx')
        (defectCoupling β r s b ρ hρ hx hx' hk) := by
  have hF' := (GaugeTheory.density_data b e hW (GaugeTheory.extra_parity b e hF)).symm ▸ hF
  rw [bulkCoupling_eq b e hW hF hK hx hx' hF']
  have h := Defect.Background.solution_add_iff (fun _ : Unit => descent b e hW _ hK) hF' hx hx'
    (cotangent_compatible 1 0 o) one_pos hc (Defect.Background.plainSources fun _ => k)
      (Defect.Background.plainSources_even fun _ => hk)
        (Defect.Background.noMomenta_data (chiralData β r s b ρ hρ) one_pos hx hx')
          (fun _ : Unit => hO) (fun _ => hp) (fun _ => hQ) (fun _ => hk₁) fun _ => hk₂
  rwa [Fintype.sum_unique] at h

/-- **The criterion for all parameters.** Let the source have the parameter `ħ x`. The bulk with the
level `K` as a background and the chiral matter define a theory with a defect for all parameter
algebras and all small even `x` if and only if `ρ` is a representation and `K` is the form
`(-1)^(r+s) Str(ρ(y) ρ(z))`. -/
theorem solution_level : (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x),
      HTProof.Defect.Solution (sourced Unit (bulk α β r s)) (cotangent 1 0 o) one_pos hc
        (compatible α β r s) P (bulkCoupling b e hW hF hK hx hx')
          (defectCoupling β r s b ρ hρ hx hx' (k := P.hbar * x) (by rw [map_mul, P.even, hx']))) ↔
    (∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧ K = (-1 : ℂ) ^ (r+s) • superForm o ρ := by
  have h0 {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) :
      x * (P.hbar * x) = P.hbar * x ^ 2 := by
    rw [← mul_assoc, ← P.central, mul_assoc, pow_two]
  constructor
  · intro h
    have h1 := (solution_iff b e hW hF hK ρ hρ hc (Parameters.coupling_mem 4) rfl _).mp
      (h _ (Parameters.truncated 4) _ (Parameters.coupling_mem 4) rfl)
    have h2 := HolomorphicGauge.parameter_ne_zero 1
    refine ⟨h1.1.resolve_left (by rw [← pow_two]; exact right_ne_zero_of_mul h2),
      LinearMap.ext fun y => LinearMap.ext fun z => smul_left_injective ℂ h2 ?_⟩
    have h3 := h1.2 y z
    rw [h0, smul_smul] at h3
    exact h3
  · rintro ⟨h1, rfl⟩ R _ _ P x hx hx'
    refine (solution_iff b e hW hF hK ρ hρ hc hx hx' _).mpr ⟨.inr h1, fun y z => ?_⟩
    rw [h0, smul_smul]
    rfl

end Solution

section Pole

variable [LieModule ℂ L V] {K₀ K₁ : LinearMap.BilinForm ℂ L} (h₀ : IsLevel K₀)
  (hn : K₀.Nondegenerate) (h₁ : IsLevel K₁)
  (hV : ∀ y : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V y ^ 3) = 0)

include h₀ hn hV in
/-- **A holomorphic gauge theory on `ℂ²`.** Let `L` have a nondegenerate symmetric invariant form
`K₀`, and let `Tr_V(y³) = 0` for all `y` in `L`, for example `V = 0`. Then the density
`½ b[c, c] + b[c, X]` defines a theory on `ℂ²`. There is no topological direction, and the anomaly
at one loop vanishes because `Tr_L((ad y)³) = 0`. -/
theorem consistent_matter : (bulk α β 1 0).Consistent (GaugeTheory.density b e 0) := by
  have := b.finiteDimensional_of_finite
  refine (holomorphicGauge_matter_iff b e two_pos).mpr fun y => (hV y).trans (trace_ad_odd hn
    (fun x y z => by rw [← lie_skew, map_neg, LinearMap.neg_apply, h₀.invariant])
      (by decide) y).symm

variable (hK : IsLevel K) (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hρ : ∀ y i j, ρ y i j ≠ 0 → o i = o j)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x k k₁ : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (hk : P.parity k = k) (hk₁ : k₁ ∈ P.ideal) (hk₂ : P.parity k₁ = k₁)

include h₁ in
/-- **Chiral matter at a pole of the level.** Let the bulk be `ℂ²` with the gauge theory of
`consistent_matter`, with the coupling `x`, and with the Chern–Simons term `½ K₁(c, ∂c)`, with an
independent coupling `k₁`. The derivative is along the defect `ℂ`. So there is one complex normal
direction and no real one, `(r,s) = (1,0)`. With the level `K` as a background, whose source has the
even parameter `k`, this is a theory with a defect if and only if

* `x² = 0` or `ρ` is a representation, and
* `K(y, z) x k = -Str(ρ(y) ρ(z)) ħ x²` for all `y` and `z` in `L`.

There is no condition on `K₁` and `k₁`. For the interpretation as four-dimensional Chern–Simons
theory see the header of this file. -/
theorem solution_pole : HTProof.Defect.Solution (sourced Unit (bulk α β 1 0)) (cotangent 1 0 o)
    one_pos one_pos (compatible α β 1 0) P
      ((intoSourced Unit (bulk α β 1 0)).space ((bulk α β 1 0).coupling P
          (GaugeTheory.chernSimons_even b K₁ 0) hk₁ hk₂) +
        bulkCoupling b e (zero_mem _) (consistent_matter b e h₀ hn hV) hK hx hx')
      (defectCoupling β 1 0 b ρ hρ hx hx' hk) ↔
    (x * x = 0 ∨ ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧
      ∀ y z, K y z • (x * k) = -(superForm o ρ y z • (P.hbar * x ^ 2)) := by
  rw [solution_add_iff b e _ _ hK ρ hρ one_pos hx hx' hk (GaugeTheory.chernSimons_base b K₁ 0) _
    (by rw [GaugeTheory.charge_chernSimons e h₁.invariant, PairingData.localClass_derivative]),
    solution_iff]
  simp only [add_zero, pow_one, neg_one_smul]

end Pole

section GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

open ChernSimons (matrixForm)
open ChiralDefect (flavors flavorParity)
open LevelInterface (isLevel_matrixForm flavors_even flavors_lie matrixForm_sub_iff)

variable {n α β : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α] [Fintype β] {V : Type*}
  [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix n n ℂ) V]
  {r s : ℕ} (b : Module.Basis α ℂ (Matrix n n ℂ)) (e : Module.Basis β ℂ V)
  {W : Alg (cotangentOdd (1+r) (0+s) (GaugeTheory.parity α β)) (1+r)}
  (hW : W ∈ baseJets (1+r) (0+s) (GaugeTheory.parity α β))
  (hF : (bulk α β r s).Consistent (GaugeTheory.density b e W)) (hc : 0 < r+s) (N₀ N₁ : ℕ) {m l : ℂ}
  (hl : Subsingleton n → l = 0)

include hl in
/-- **Chiral matter in the fundamental representation of `gl_n`**, `n ≥ 1`. Let the level of the
background be `m tr(y z) + l tr(y) tr(z)`, in units of `ħ x²`. For `n = 1` the two forms are equal,
and it is assumed that `l = 0`. The matter of the bulk is in any representation `V`. For `N₀` even
and `N₁` odd fields in `ℂ^n` on the defect this is a theory with a defect for all parameters if and
only if `m = (-1)^(r+s) (N₀ - N₁)` and `l = 0`. -/
theorem solution_gl : (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R)
    (hx : x ∈ P.ideal) (hx' : P.parity x = x),
      HTProof.Defect.Solution (sourced Unit (bulk α β r s)) (cotangent 1 0 (flavorParity n N₀ N₁))
        one_pos hc (compatible α β r s) P
          (bulkCoupling b e hW hF (isLevel_matrixForm m l) hx hx')
            (defectCoupling β r s b (flavors n N₀ N₁) (flavors_even N₀ N₁) hx hx'
              (k := P.hbar * x) (by rw [map_mul, P.even, hx']))) ↔
      m = (-1) ^ (r+s) * (N₀ - N₁) ∧ l = 0 := by
  rw [solution_level, and_iff_right (flavors_lie N₀ N₁)]
  have h0 : matrixForm (n := n) 0 0 = 0 :=
    LinearMap.ext fun y => LinearMap.ext fun z => by simp [ChernSimons.matrixForm_apply]
  rcases neg_one_pow_eq_or ℂ (r+s) with h | h
  · rw [h, one_smul, one_mul, ← neg_inj, ← zero_sub, ← h0,
      matrixForm_sub_iff N₀ N₁ fun h1 => (hl h1).symm, zero_sub, neg_eq_iff_eq_neg, neg_sub,
      eq_comm (a := 0)]
  · rw [h, neg_one_smul ℂ (superForm _ _), ← sub_zero (matrixForm m l), ← h0,
      matrixForm_sub_iff N₀ N₁ hl, sub_zero, neg_one_mul, neg_sub]

end GeneralLinear

end SourcedLevel
end HTProof.Pairing.Examples
end

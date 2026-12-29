module

public import HTProof.Examples.ChiralSurface
public import HTProof.Fields.Wall.JumpingTerms

/-!
# Interfaces at which a Chern–Simons level jumps

Layer D, statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the interface `ℂ^h × ℝ^t` is
where the last real coordinate `u` vanishes. The fields of the bulk are defined on both sides, and
one term of the coupling depends on the position.

**Counterterms.** The general statement on interfaces at which a term of the bulk without momenta
jumps is `Wall.isTheory_jump_iff` in `Fields/Wall/JumpingTerms.lean`: the anomaly of the interface
can be cancelled by such a jump. This is anomaly inflow. Here the term is the Chern–Simons term.

**Chern–Simons levels.** Let `(H,T) = (1,1)`, so the interface is a surface `ℂ` in `ℂ × ℝ`. Let `L`
be a finite-dimensional complex Lie algebra with a basis `b_a`, and `V` a finite-dimensional
representation. The bulk is the gauge theory with the density `½ b[c, c] + b[c, X] + W`, with matter
`X` in `V` and any BRST closed density `W` without momenta, for example an invariant superpotential
(`GaugeTheory.lean`). To this we add the Chern–Simons term `½ K₀(c, ∂c) ⊗ k` for `u < 0` and
`½ K₁(c, ∂c) ⊗ k` for `u > 0`, with symmetric invariant forms `K₀` and `K₁` on `L`. On the interface
there are chiral fields `Y^j` with the parities `o j` and their momenta `b_j`, with the coupling
`-∑ b_i ρ(c)^i_j Y^j ⊗ x` for a linear map `ρ` from `L` to the even matrices. An odd field with its
momentum is a chiral fermion (a `bc` system), an even one is a `βγ` system. This is a perturbative
theory if and only if

* `x² = 0`, or `ρ` is a representation of `L`, and
* `(K₁(y, z) - K₀(y, z)) k = Str(ρ(y) ρ(z)) ħ x²` for all `y` and `z` in `L`

(`gaugeInterface_iff`, `gaugeInterface_level_iff`). Here `Str` is the trace over the even fields
minus the trace over the odd ones. So **the jump of the level is the anomaly of the chiral matter**.
The matter of the bulk does not contribute, because its fields are continuous at the interface. For
`k = ħ x²` and all parameters the condition is that `ρ` is a representation and `K₁ - K₀` the form
`Str(ρ(y) ρ(z))` (`gaugeInterface_all_iff`). For even fields in a representation `M₀` and odd fields
in `M₁` this form is the difference of the trace forms (`gaugeInterface_matter_iff`). For `gl_n`
with the levels `k_i tr(y z) + l_i tr(y) tr(z)`, where `l₀ = l₁` is assumed if `n = 1`, and with
`N₀` `βγ` systems and `N₁` chiral fermions in `ℂ^n`, the condition is

  `k₀ - k₁ = N₁ - N₀` and `l₀ = l₁`

(`gaugeInterface_gl_iff`). One chiral fermion in `ℂ^n` changes the level by one, and the level is
larger on the side `u < 0`. For equal levels see `chiralMatter_iff` in `ChiralDefect.lean`.

**Orientation and normalization of the levels.** This paragraph is not formalized. `SPEC.md` uses
the measure `dz / (2πi)` and orients `ℂ × ℝ` by `-d(Re z) ∧ d(Im z) ∧ du`, the opposite of the usual
orientation. Let `k = ħ x²`, and for a number `x ≠ 0` let `c' = x c` and `b' = b / x`. Then the
exponent of the path integral, the action divided by `ħ`, is on each side the integral of `b' (d c'
+ ½ [c', c']) / ħ + ½ K_i(c', ∂c')`, where `d` is the free operator. Let `K_i = k_i tr`, and let `A`
be the connection with the components `c'` along `dz̄` and `du` and with `b' = -ħ k_i A_z`. Then the
exponent is `(i k_i / 4π) ∫ tr(A dA + ⅔ A³)`, up to a total derivative, where now `d` is the de Rham
differential and the covariant derivative is `d + A`. For the Hermitian gauge field `a = i A` and
the usual orientation it is `(i k_i / 4π) ∫ tr(a da - (2i/3) a³)`. So `k_i` is the level with its
usual sign, and the chiral fields are holomorphic in `z`. That levels have to be integers is not
seen in perturbation theory.

**Sources.** The condition on the levels for chiral matter in representations on a wall is stated by
Gadde–Gukov–Putrov (arXiv:1306.4320, section 4.3). That the level jumps at an interface by the level
of the currents on it is stated by Costello (arXiv:1610.04144, section 11.3 for free fermions, and
section 11.6 as an argument of Gaiotto), Gaiotto–Rapčák (arXiv:1703.00982, section 4) and
Gaiotto–Zeng (arXiv:2603.08783, section 2.1). In the model of Callan and Harvey, a fermion in three
dimensions whose mass changes its sign at a wall, Chandrasekharan (hep-th/9311050, equations (30) to
(40)) computes at one loop, for an abelian gauge field and in the limit of a large mass, that a
Chern–Simons term with a step function as coefficient is induced, and that its variation cancels
that of the chiral mode on the wall. Callan–Harvey and Naculich had suggested this (see the papers
cited there). On a wall `ℂ²` in `ℂ² × ℝ` Oh–Zhou (arXiv:2105.09537, section 3.5) cancel the anomaly
of chiral fields by a jump of the non-commutativity parameter of five-dimensional Chern–Simons
theory. The algebra of the condition on the level is in Gui–Li–Zeng (arXiv:2212.11252, section 6.3).
Here the statement on the level is an equivalence for sums over graphs, to all orders.

**Not covered.** Fields of the bulk which jump at the interface, and theories with different fields
on the two sides.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.GaugeInterface

open Operator TensorProduct Defect.Intrinsic
open ChiralSurface
open LevelInterface (IsLevel)
open scoped Classical

section Gauge

variable {α β κ R : Type} [Fintype α] [Fintype β] [Fintype κ] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) {W : Alg (cotangentOdd (1+0) (0+1) (GaugeTheory.parity α β)) (1+0)}
  (hW : W ∈ baseJets (1+0) (0+1) (GaugeTheory.parity α β))
  (hp : Homogeneous (cotangentOdd (1+0) (0+1) (GaugeTheory.parity α β)) (1+0+(0+1)) W)
  {o : κ → Bool} (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hρ : ∀ y i j, ρ y i j ≠ 0 → o i = o j)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (hk : k ∈ P.ideal) (hk' : P.parity k = k) (K K₀ K₁ : LinearMap.BilinForm ℂ L)

/-- **The coupling of the bulk**, `(½ b[c, c] + b[c, X] + W) ⊗ x + ½ K(c, ∂c) ⊗ k`. -/
abbrev gaugeCoupling : (bulk α β 0 1).SpaceAt P (1+0+(0+1)) :=
  Wall.jumpCoupling (GaugeTheory.data b e hW hp) hx hx' hk hk' (GaugeTheory.chernSimons_even b K 0)

variable [LieModule ℂ L V] {K₀ K₁}
  (hw : (bulk α β 0 1).localClass (GaugeTheory.charge b e W) = 0) (h₀ : IsLevel K₀)
  (h₁ : IsLevel K₁)

include hw h₀ h₁

omit h₀ h₁ [Fintype κ] in
/-- The charge of the density of the bulk acts on the ghosts by `𝒬 c = ½ [c, c]`. -/
theorem gaugeField_data : ChiralDefect.GaugeField (r := 0) (t := 0) (bulk α β 0 1)
    (GaugeTheory.data b e hW hp).density b (gauge β 0) := by
  have h : (bulk α β 0 1).Consistent (GaugeTheory.data b e hW hp).density :=
    MomentumData.consistent _ le_rfl (GaugeTheory.charge_variation b e) hw
  rw [GaugeTheory.density_data] at h ⊢
  exact ChiralDefect.gaugeField_gauge (h := 1) (r := 0) (t := 0) (s := 1) b e hW h

/-- **The vector field on an interface with chiral matter at which the level jumps**,
`[𝒬 E] ⊗ x² + ½ ∑ [∂c^p c^q] ⊗ ((K₁ - K₀)(b_p, b_q) k - Str(ρ(b_p) ρ(b_q)) ħ x²)` with the density
`E = -∑ b_i ρ(c)^i_j Y^j`. The first term is classical, the second one is the change of the level,
and the third one is the anomaly at one loop. -/
theorem gaugeInterface_eta : (Wall.eta one_pos (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
    (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β 0 1 b ρ hρ hx hx')).val =
      (line (bulk α β 0 1) o).localClass ((chiralData β 0 1 b ρ hρ).charge one_pos
        ((GaugeTheory.data b e hW hp).density_parity (by omega))
          (chiralData β 0 1 b ρ hρ).density) ⊗ₜ[ℂ] (x * x) +
        ∑ p, ∑ q, levelClass β 0 1 o p q ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • ((K₁ (b p) (b q) - K₀ (b p) (b q)) • k -
          superForm o ρ (b p) (b q) • (P.hbar * x ^ 2))) := by
  let D := GaugeTheory.data b e hW hp
  have hb : (bulk α β 0 1).Consistent D.density :=
    D.consistent le_rfl (GaugeTheory.charge_variation b e) hw
  have hb' : (bulk α β 0 1).Consistent (GaugeTheory.density b e W) := by
    rwa [← GaugeTheory.density_data b e hW hp]
  have hm : TreeCoupled (r := 0) (t := 0) (bulk α β 0 1) D.density (Set.range Sum.inl) := by
    rw [GaugeTheory.density_data]
    exact ChiralDefect.treeCoupled_gauge (h := 1) (r := 0) (t := 0) (s := 1) b e hW hb' subset_rfl
  have hδ : LettersFrom (Set.range Sum.inl) (chiralCoupling β 0 1 b ρ hρ hx hx') :=
    lettersFrom_density ((chiralData β 0 1 b ρ hρ).density_parity one_pos)
      (wordSpan_mono _ (fun _ _ h => h.2) (chiralData β 0 1 b ρ hρ).density_word) hx hx'
  have e1 := Wall.eta_jump D (GaugeTheory.chernSimons_base b K₀ 0)
    (GaugeTheory.chernSimons_base b K₁ 0) (GaugeTheory.chernSimons_even b K₀ 0)
      (GaugeTheory.chernSimons_even b K₁ 0) hx hx' hk hk' (cotangent_compatible 1 0 o) one_pos hδ
  have e2 := chiralDefect_eta (r := 0) (s := 1) (B := Set.range Sum.inl)
    (gaugeField_data b e hW hp hw) (fun a => ⟨.inl a, rfl⟩) hρ (zero_mem _) Homogeneous.zero one_pos
      hb hm P hx hx'
  have h3 {K : LinearMap.BilinForm ℂ L} (hK : IsLevel K) :
      (line (bulk α β 0 1) o).localClass (restrictOp (bulk α β 0 1) (cotangent 1 0 o)
        (GaugeTheory.chernSimons b K 0)) = _ := restrict_chernSimons (r := 0) (s := 1) b hK
  rw [e1, FiniteCoupling.eta_ofSmall (cotangent_compatible 1 0 o) one_pos one_pos, map_sub, map_sub,
    h3 h₁, h3 h₀]
  refine (congrArg (_ + ·) e2).trans ?_
  have final (Q X₀ X₁ Y : In (line (bulk α β 0 1) o).odd 1) :
      (-1 : ℂ) ^ (1 + 0) • (-((2 : ℂ)⁻¹ • X₁) - -((2 : ℂ)⁻¹ • X₀)) ⊗ₜ[ℂ] k +
        ((-1 : ℂ) ^ (1 + 0 + (0 + 1)) • Q ⊗ₜ[ℂ] (x * x) - (2 : ℂ)⁻¹ • Y ⊗ₜ[ℂ] (P.hbar * x ^ 2)) =
      Q ⊗ₜ[ℂ] (x * x) + (2 : ℂ)⁻¹ • ((X₁ - X₀) ⊗ₜ[ℂ] k - Y ⊗ₜ[ℂ] (P.hbar * x ^ 2)) := by
    rw [show (-1 : ℂ) ^ (1 + 0 + (0 + 1)) = 1 by norm_num, show (-1 : ℂ) ^ (1 + 0) = -1 by norm_num]
    simp only [sub_tmul, neg_tmul, ← smul_tmul']
    module
  rw [sum_levelClass]
  simp only [sub_smul, Finset.sum_sub_distrib]
  exact final _ _ _ _

/-- **Chiral matter on an interface at which the level jumps.** Let `½ b[c, c] + b[c, X] + W`
define a gauge theory with matter on `ℂ × ℝ`, and let the level be `K₀ k` for `u < 0` and `K₁ k` for
`u > 0`. Couple the chiral fields on the interface `ℂ` to the gauge field by a linear map `ρ` from
`L` to the even matrices. This is a perturbative theory if and only if

* `x² = 0` or `ρ` is a representation, and
* `(K₁(y, z) - K₀(y, z)) k = Str(ρ(y) ρ(z)) ħ x²` for all `y` and `z` in `L`. -/
theorem gaugeInterface_iff : Wall.IsTheory (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
    (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β 0 1 b ρ hρ hx hx') ↔
      (x * x = 0 ∨ ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧
        ∀ y z, (K₁ y z - K₀ y z) • k = superForm o ρ y z • (P.hbar * x ^ 2) := by
  let D := GaugeTheory.data b e hW hp
  -- the couplings of the bulk
  have h2 {K : LinearMap.BilinForm ℂ L} (hK : IsLevel K) : bulkEta (cotangent_compatible _ _ _)
      (Defect.dim_pos one_pos) (gaugeCoupling b e hW hp hx hx' hk hk' K) = 0 := by
    refine (D.eta_add_potential_zero (GaugeTheory.chernSimons_base b K 0)
      (GaugeTheory.chernSimons_even b K 0) le_rfl (P.withLoop _) hx hx' hk hk'
        (GaugeTheory.charge_variation b e) hw).mpr ?_
    rw [show (bulk α β 0 1).localClass (D.charge (GaugeTheory.chernSimons b K 0)) = 0 from
      (congrArg _ (GaugeTheory.charge_chernSimons e hK.invariant 0)).trans
        (PairingData.localClass_derivative _ 0 _), zero_tmul]
  let T : L →ₗ[ℂ] L →ₗ[ℂ] R := (K₁ - K₀).compr₂ (.toSpanSingleton ℂ R k) -
    (superForm o ρ).compr₂ (.toSpanSingleton ℂ R (P.hbar * x ^ 2))
  have hT : T = 0 ↔ ∀ y z, (K₁ y z - K₀ y z) • k = superForm o ρ y z • (P.hbar * x ^ 2) :=
    LinearMap.ext_iff₂.trans (forall₂_congr fun y z => sub_eq_zero (G := R))
  rw [Wall.isTheory_iff (cotangent_compatible _ _ _) (cotangent_compatible 1 0 o) one_pos,
    and_iff_right (h2 h₀), and_iff_right (h2 h₁), Subtype.ext_iff,
    gaugeInterface_eta b e hW hp ρ hρ hx hx' hk hk' hw h₀ h₁, ← hT]
  refine anomaly_zero_iff b ρ hρ (gaugeField_data b e hW hp hw) one_pos _ T fun p q => ?_
  change (K₁ (b p) (b q) - K₀ (b p) (b q)) • k - superForm o ρ (b p) (b q) • (_ : R) = _
  rw [h₁.symm, h₀.symm, superForm_apply, superTrace_comm (hρ (b p))]
  rfl

/-- **The jump of the level is the anomaly.** Let the chiral matter be in a representation `ρ`. The
interface is a perturbative theory if and only if `(K₁ - K₀) k` is the form `Str(ρ(y) ρ(z)) ħ x²`.
-/
theorem gaugeInterface_level_iff (hr : ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) :
    Wall.IsTheory (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
      (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β 0 1 b ρ hρ hx hx') ↔
        ∀ y z, (K₁ y z - K₀ y z) • k = superForm o ρ y z • (P.hbar * x ^ 2) := by
  rw [gaugeInterface_iff b e hW hp ρ hρ hx hx' hk hk' hw h₀ h₁, and_iff_right (.inr hr)]

omit h₀ h₁ [Ring R] [Algebra ℂ R] in
/-- **The criterion for all parameters.** Let the levels be `K₀` for `u < 0` and `K₁` for `u > 0` in
units of `ħ x²`. The interface is a perturbative theory for all parameter algebras and all small
even `x` if and only if `ρ` is a representation and `K₁ - K₀` is the form `Str(ρ(y) ρ(z))`. -/
theorem gaugeInterface_all_iff (h₀ : IsLevel K₀) (h₁ : IsLevel K₁) :
    (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x), Wall.IsTheory
        (gaugeCoupling b e hW hp hx hx' (P.unit_mem hx) (P.unit_even hx') K₀)
        (gaugeCoupling b e hW hp hx hx' (P.unit_mem hx) (P.unit_even hx') K₁)
          (chiralCoupling β 0 1 b ρ hρ hx hx')) ↔
      (∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧ K₁ - K₀ = superForm o ρ := by
  constructor
  · intro h
    have h3 := (gaugeInterface_iff b e hW hp ρ hρ (Parameters.coupling_mem 4) rfl _ _ hw h₀ h₁).mp
      (h _ (Parameters.truncated 4) _ (Parameters.coupling_mem 4) rfl)
    have h4 := PairingData.parameter_ne_zero 1
    refine ⟨h3.1.resolve_left (by rw [← pow_two]; exact right_ne_zero_of_mul h4),
      LinearMap.ext fun y => LinearMap.ext fun z => ?_⟩
    exact smul_left_injective ℂ h4 (h3.2 y z)
  · rintro ⟨h3, h4⟩ R _ _ P x hx hx'
    refine (gaugeInterface_iff b e hW hp ρ hρ hx hx' _ _ hw h₀ h₁).mpr ⟨.inr h3, fun y z => ?_⟩
    rw [← h4]
    rfl

section Matter

variable {β₀ β₁ : Type} {M₀ M₁ : Type*} [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀]
  [LieModule ℂ L M₀] [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀) (m₁ : Module.Basis β₁ ℂ M₁)

/-- **Chiral matter in any representations.** For even fields in `M₀` and odd fields in `M₁` on the
interface this is a perturbative theory if and only if `(K₁ - K₀) k` is the trace form of `M₀` minus
the trace form of `M₁`, multiplied by `ħ x²`. -/
theorem gaugeInterface_matter_iff : Wall.IsTheory (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
    (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β 0 1 b (ChiralDefect.action m₀ m₁)
      (ChiralDefect.action_even m₀ m₁) hx hx') ↔ ∀ y z, (K₁ y z - K₀ y z) • k =
        (LieModule.traceForm ℂ L M₀ y z - LieModule.traceForm ℂ L M₁ y z) • (P.hbar * x ^ 2) := by
  rw [gaugeInterface_level_iff b e hW hp _ _ hx hx' hk hk' hw h₀ h₁
    (ChiralDefect.action_lie m₀ m₁), ChiralDefect.superForm_action]
  rfl

end Matter

end Gauge

section GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

open ChernSimons (matrixForm)
open ChiralDefect (flavors flavorParity)
open LevelInterface (isLevel_matrixForm flavors_even flavors_lie matrixForm_sub_iff)

variable {n α β : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α] [Fintype β] {V : Type*}
  [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix n n ℂ) V] [LieModule ℂ (Matrix n n ℂ) V]
  (b : Module.Basis α ℂ (Matrix n n ℂ)) (e : Module.Basis β ℂ V)
  {W : Alg (cotangentOdd (1+0) (0+1) (GaugeTheory.parity α β)) (1+0)}
  (hW : W ∈ baseJets (1+0) (0+1) (GaugeTheory.parity α β))
  (hp : Homogeneous (cotangentOdd (1+0) (0+1) (GaugeTheory.parity α β)) (1+0+(0+1)) W)
  (hw : (bulk α β 0 1).localClass (GaugeTheory.charge b e W) = 0) (N₀ N₁ : ℕ) {k₀ k₁ l₀ l₁ : ℂ}
  (hl : Subsingleton n → l₀ = l₁)

include hw hl in
/-- **Chiral matter in the fundamental representation of `gl_n`**, `n ≥ 1`. Let the levels be `k₀
tr(y z) + l₀ tr(y) tr(z)` for `u < 0` and `k₁ tr(y z) + l₁ tr(y) tr(z)` for `u > 0`, in units of `ħ
x²`. For `n = 1` the two forms are equal, and it is assumed that `l₀ = l₁`. The matter of the bulk
is in any representation `V`. For `N₀` `βγ` systems and `N₁` chiral fermions in `ℂ^n` on the
interface this is a perturbative theory for all parameters if and only if `k₀ - k₁ = N₁ - N₀` and
`l₀ = l₁`. -/
theorem gaugeInterface_gl_iff :
    (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x), Wall.IsTheory
        (gaugeCoupling b e hW hp hx hx' (P.unit_mem hx) (P.unit_even hx') (matrixForm k₀ l₀))
        (gaugeCoupling b e hW hp hx hx' (P.unit_mem hx) (P.unit_even hx') (matrixForm k₁ l₁))
          (chiralCoupling β 0 1 b (flavors n N₀ N₁) (flavors_even N₀ N₁) hx hx')) ↔
      k₀ - k₁ = N₁ - N₀ ∧ l₀ = l₁ := by
  rw [gaugeInterface_all_iff b e hW hp _ _ hw (isLevel_matrixForm k₀ l₀) (isLevel_matrixForm k₁ l₁),
    and_iff_right (flavors_lie N₀ N₁), ← matrixForm_sub_iff N₀ N₁ hl, ← neg_sub, neg_eq_iff_eq_neg]

end GeneralLinear

end HTProof.Pairing.Examples.GaugeInterface
end

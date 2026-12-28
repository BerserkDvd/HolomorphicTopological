module

public import HTProof.Examples.ChiralDefect
public import HTProof.Examples.LevelInterface.Levels
public import HTProof.Fields.TreeDensities
public import HTProof.Fields.Wall.Difference

/-!
# Interfaces at which a counterterm of the bulk jumps

Layer D, statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the interface `ℂ^h × ℝ^t` is
where the last real coordinate `u` vanishes. The fields of the bulk are defined on both sides, and
one term of the coupling depends on the position.

**Counterterms.** Let the density `F = ∑ b_a Q^a + W` be linear in the momenta and define a theory,
with the BRST charge `𝒬 X^a = Q^a`. Let `O₀` and `O₁` be densities without momenta, and let `x` and
`k` be independent small even parameters. The coupling of the bulk is `F ⊗ x + O₀ ⊗ k` for `u < 0`
and `F ⊗ x + O₁ ⊗ k` for `u > 0`. Let `δ` be any coupling on the interface without momenta of the
bulk, with or without fields of the interface. These couplings define a theory if and only if
`[𝒬 O₀] ⊗ x k = [𝒬 O₁] ⊗ x k = 0` and

  `(-1)^(h+t+1) [(O₁ - O₀)|_Y] ⊗ k = η_Y(F ⊗ x, δ)`

(`isTheory_jump_iff`, from the formula `eta_jump` for the vector field). So the anomaly
`η_Y(F ⊗ x, δ)` of the interface in the theory `F ⊗ x` can be cancelled by a counterterm in the bulk
which jumps at the interface: this is anomaly inflow.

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
of the currents on it is stated by Costello (arXiv:1610.04144, section 11.6, as an argument of
Gaiotto), Gaiotto–Rapčák (arXiv:1703.00982, section 4) and Gaiotto–Zeng (arXiv:2603.08783, section
2.1). Here it is an equivalence for sums over graphs, to all orders.

**Not covered.** Fields of the bulk which jump at the interface, and theories with different fields
on the two sides.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.GaugeInterface

open Operator Koszul TensorProduct Defect.Intrinsic
open ChiralDefect (superForm)
open LevelInterface (IsLevel)
open scoped Classical

section Jump

variable {κ ν R : Type} [Fintype κ] {h t : ℕ} {q : κ → Bool} {A : PairingData ν h t}
  (D : MomentumData (h+0) (t+1) q) {O₀ O₁ : Alg (cotangentOdd (h+0) (t+1) q) (h+0)}
  (hO₀ : O₀ ∈ baseJets (h+0) (t+1) q) (hO₁ : O₁ ∈ baseJets (h+0) (t+1) q)
  (p₀ : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O₀)
  (p₁ : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O₁)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (hk : k ∈ P.ideal) (hk' : P.parity k = k)

/-- The coupling `F ⊗ x + O ⊗ k` of the bulk, for the density `F = ∑ b_a Q^a + W` and a density `O`
without momenta. -/
abbrev bulkCoupling {O : Alg (cotangentOdd (h+0) (t+1) q) (h+0)}
    (p : Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) O) :
    (cotangent (h+0) (t+1) q).SpaceAt P (h+0+(t+1)) :=
  (cotangent (h+0) (t+1) q).coupling P (D.density_parity (by omega)) hx hx' +
    (cotangent (h+0) (t+1) q).coupling P p hk hk'

omit [Fintype κ] in
theorem fields_unpaired : ∀ i ∈ Set.range (Sum.inl : κ → κ ⊕ κ),
    ∀ j ∈ Set.range (Sum.inl : κ → κ ⊕ κ), (cotangent (h+0) (t+1) q).pair i j = 0 := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rfl

theorem density_near : D.density ∈ wordSpan (cotangent (h+0) (t+1) q).odd fun _ a =>
    ∀ i j, a i ∉ Set.range (Sum.inl : κ → κ ⊕ κ) → a j ∉ Set.range (Sum.inl : κ → κ ⊕ κ) →
      i = j := by
  have hS (i : κ ⊕ κ) (hi : i ∉ Set.range Sum.inl) : i.isRight = true := by
    rcases i with i | i
    exacts [absurd ⟨i, rfl⟩ hi, rfl]
  exact wordSpan_mono _ (fun _ a h i j hi hj => h i j (hS _ hi) (hS _ hj)) D.density_word

include hO₀ hO₁ in
/-- **The jump of a counterterm in the vector field on the interface.** For the couplings
`F ⊗ x + O₀ ⊗ k` for `u < 0` and `F ⊗ x + O₁ ⊗ k` for `u > 0` of the bulk and any coupling `δ` on
the interface without momenta of the bulk, the vector field is
`(-1)^(h+t) [(O₁ - O₀)|_Y] ⊗ k + η_Y(F ⊗ x, δ)`. -/
theorem eta_jump (hA : A.fields.Compatible) (hd : 0 < h+t)
    {δ : FiniteCoupling (cotangent (h+0) (t+1) q) A P}
    (hδ : Wall.LettersFrom (Set.range Sum.inl) δ) :
    (Wall.eta hd (bulkCoupling D hx hx' hk hk' p₀) (bulkCoupling D hx hx' hk hk' p₁) δ).val =
      (-1 : ℂ)^(h+t) • (theory (cotangent (h+0) (t+1) q).odd A 0).localClass
        (restrictOp _ A (O₁ - O₀)) ⊗ₜ[ℂ] k +
          (FiniteCoupling.eta hd one_pos ((cotangent (h+0) (t+1) q).coupling P
            (D.density_parity (by omega)) hx hx') δ).val :=
  Wall.eta_density (cotangent_compatible _ _ _) hA hd fields_unpaired _ (density_near D) p₀
    (adjoin_wordSpan _ _ hO₀) p₁ (adjoin_wordSpan _ _ hO₁) hk hk' hx hx' hδ

include hO₀ hO₁ in
/-- **Interfaces at which a counterterm of the bulk jumps.** Let `F` define a theory in the bulk.
The couplings `F ⊗ x + O₀ ⊗ k` for `u < 0`, `F ⊗ x + O₁ ⊗ k` for `u > 0` and `δ` on the interface
define a perturbative theory if and only if `[𝒬 O₀] ⊗ x k = 0`, `[𝒬 O₁] ⊗ x k = 0` and
`(-1)^(h+t) [(O₁ - O₀)|_Y] ⊗ k + η_Y(F ⊗ x, δ) = 0`. -/
theorem isTheory_jump_iff (hA : A.fields.Compatible) (hd : 0 < h+t)
    (hQ : ∀ a, D.charge (D.Q a) = 0)
    (hW : (cotangent (h+0) (t+1) q).localClass (D.charge D.W) = 0)
    {δ : FiniteCoupling (cotangent (h+0) (t+1) q) A P}
    (hδ : Wall.LettersFrom (Set.range Sum.inl) δ) :
    Wall.IsTheory (bulkCoupling D hx hx' hk hk' p₀) (bulkCoupling D hx hx' hk hk' p₁) δ ↔
      (cotangent (h+0) (t+1) q).localClass (D.charge O₀) ⊗ₜ[ℂ] (x * k) = 0 ∧
      (cotangent (h+0) (t+1) q).localClass (D.charge O₁) ⊗ₜ[ℂ] (x * k) = 0 ∧
      (-1 : ℂ)^(h+t) • (theory (cotangent (h+0) (t+1) q).odd A 0).localClass
        (restrictOp _ A (O₁ - O₀)) ⊗ₜ[ℂ] k +
          (FiniteCoupling.eta hd one_pos ((cotangent (h+0) (t+1) q).coupling P
            (D.density_parity (by omega)) hx hx') δ).val = 0 := by
  rw [Wall.isTheory_iff (cotangent_compatible _ _ _) hA hd]
  refine and_congr (D.eta_add_potential_zero hO₀ p₀ (Nat.succ_pos t) (P.withLoop _) hx hx' hk hk'
    hQ hW) (and_congr (D.eta_add_potential_zero hO₁ p₁ (Nat.succ_pos t) (P.withLoop _) hx hx' hk hk'
      hQ hW) ?_)
  rw [Subtype.ext_iff, eta_jump D hO₀ hO₁ p₀ p₁ hx hx' hk hk' hA hd hδ]
  rfl

end Jump

section Independence

variable {ι κ : Type} [Fintype ι] [Fintype κ] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {o : κ → Bool} {B : Set ι} {F : Alg G.odd (h+r)}

/-- **The terms with and without momenta of the defect are independent.** Let a sum of `z [𝒬 E]`,
for `E = (-1)^(r+s) ∑ b_a R^a + U`, and of the class of an operator `y` without momenta be zero.
Then `z 𝒬 R^a = 0` for all `a`, and the class of `z 𝒬 U + y` is zero. -/
theorem terms_independent (D : DefectData G o B) (hc : 0 < r+s)
    (hF : Homogeneous G.odd (h+r+(t+s)) F) {y : Alg (line G o).odd h} (hy : y ∈ defectBase G o B)
    {z : ℂ}
    (h0 : z • (line G o).localClass (D.charge hc hF D.density) + (line G o).localClass y = 0) :
    (∀ a, z • D.charge hc hF (D.R a) = 0) ∧
      (line G o).localClass (z • D.charge hc hF D.U + y) = 0 := by
  rw [← map_smul, ← map_add, D.charge_density, smul_add, Finset.smul_sum, add_assoc] at h0
  simp only [← mul_smul_comm] at h0
  have h1 (a : κ) : z • D.charge hc hF (D.R a) = 0 := by
    have h2 := (euler_linear (fun a => Subalgebra.smul_mem _ (Subalgebra.smul_mem _
      (D.charge_base hc hF (D.baseR a)) _) z) (add_mem (Subalgebra.smul_mem _
        (D.charge_base hc hF D.baseU) z)
          (defectBase_mono (Set.subset_univ _) hy)) a).symm.trans ((line G o).euler_class _ h0)
    rw [smul_comm] at h2
    exact (smul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
  refine ⟨h1, ?_⟩
  rwa [Finset.sum_eq_zero fun a _ => by rw [smul_comm, h1, smul_zero, mul_zero], zero_add] at h0

end Independence

section Gauge

/-- The coefficient `ħ x²` is small. -/
theorem unit_mem {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x : R} (hx : x ∈ P.ideal) :
    P.hbar * x ^ 2 ∈ P.ideal := by
  rw [pow_two]
  exact P.ideal.mul_mem_left _ (P.ideal.mul_mem_left _ hx)

/-- The coefficient `ħ x²` is even. -/
theorem unit_even {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {x : R}
    (hx' : P.parity x = x) : P.parity (P.hbar * x ^ 2) = P.hbar * x ^ 2 := by
  rw [map_mul, map_pow, hx', P.even]

variable {α β κ R : Type} [Fintype α] [Fintype β] [Fintype κ] {L V : Type*} [LieRing L]
  [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) {W : Alg (cotangentOdd (1+0) (0+1) (GaugeTheory.parity α β)) (1+0)}
  (hW : W ∈ baseJets (1+0) (0+1) (GaugeTheory.parity α β))
  (hp : Homogeneous (cotangentOdd (1+0) (0+1) (GaugeTheory.parity α β)) (1+0+(0+1)) W)
  {o : κ → Bool} (ρ : L →ₗ[ℂ] Matrix κ κ ℂ) (hρ : ∀ y i j, ρ y i j ≠ 0 → o i = o j)
  [Ring R] [Algebra ℂ R] {P : Parameters R} {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x)
  (hk : k ∈ P.ideal) (hk' : P.parity k = k) (K K₀ K₁ : LinearMap.BilinForm ℂ L)

variable (α β) in
/-- The free fields of the bulk `ℂ × ℝ`: the gauge field `c^a`, the matter fields `X^i`, and their
momenta. -/
abbrev bulk : PairingData ((α ⊕ β) ⊕ (α ⊕ β)) (1+0) (0+1) :=
  cotangent (1+0) (0+1) (GaugeTheory.parity α β)

/-- **The coupling of the bulk**, `(½ b[c, c] + b[c, X] + W) ⊗ x + ½ K(c, ∂c) ⊗ k`. -/
abbrev gaugeCoupling : (bulk α β).SpaceAt P (1+0+(0+1)) :=
  bulkCoupling (GaugeTheory.data b e hW hp) hx hx' hk hk' (GaugeTheory.chernSimons_even b K 0)

/-- The gauge field, as a letter on the interface. -/
abbrev gauge (a : α) : Jet ((α ⊕ β) ⊕ (α ⊕ β)) 0 := (.inl (.inl a), 0)

variable (β) in
/-- The data of the density `-∑ b_i ρ(c)^i_j Y^j` on the interface. -/
abbrev chiralData : DefectData (bulk α β) o (Set.range Sum.inl) :=
  ChiralDefect.data (g := gauge) (N := fun a => ρ (b a)) (fun _ => rfl) (fun a => ⟨.inl a, rfl⟩)
    (fun a => hρ (b a)) (zero_mem _) Homogeneous.zero

variable (β) in
/-- **The coupling of the chiral matter on the interface**, `-∑ b_i ρ(c)^i_j Y^j ⊗ x`. -/
abbrev chiralCoupling : FiniteCoupling (bulk α β) (cotangent 1 0 o) P :=
  .ofSmall ((line (bulk α β) o).coupling P ((chiralData β b ρ hρ).density_parity one_pos) hx hx')

variable (β o) in
/-- The classes `[∂c^p c^q]` on the interface. -/
abbrev levelClass (p q : α) : In (line (bulk α β) o).odd 1 :=
  (line (bulk α β) o).localClass ((derivatives _ 1).D 0 (ChiralDefect.ghost (bulk α β) o gauge p) *
    ChiralDefect.ghost (bulk α β) o gauge q)

omit [Fintype β] [Fintype κ] in
variable {K} in
/-- The restriction of the Chern–Simons term is `-½ ∑ K(b_p, b_q) [∂c^p c^q]`. -/
theorem restrict_chernSimons (hK : IsLevel K) : (line (bulk α β) o).localClass
    (restrictOp (bulk α β) (cotangent 1 0 o) (GaugeTheory.chernSimons b K 0)) =
      -((2 : ℂ)⁻¹ • ∑ p, ∑ q, K (b p) (b q) • levelClass β o p q) := by
  let c := ChiralDefect.ghost (h := 1) (bulk α β) o gauge
  have h1 (p : Fin (1+0) → ℕ) (a : α) : restrictOp (bulk α β) (cotangent 1 0 o)
      (jet _ (.inl (.inl a)) p) = jet (line (bulk α β) o).odd (.inl (gauge a)) p := by
    rw [restrictOp_jet]
    exact congrArg₂ (jet _) (congrArg Sum.inl (Prod.ext rfl (Subsingleton.elim _ _))) rfl
  have h2 (q : α) : restrictOp (bulk α β) (cotangent 1 0 o)
      ((derivatives _ (1+0)).D 0 (GaugeTheory.ghost q)) = (derivatives _ 1).D 0 (c q) := by
    rw [GaugeTheory.ghost, step, h1]
    exact (step _ _ _ _).symm
  have h3 (p q : α) : c p * (derivatives _ 1).D 0 (c q) = -((derivatives _ 1).D 0 (c q) * c p) := by
    have h4 := ChiralDefect.ghost_odd (G := bulk α β) (o := o) (g := gauge) (h := 1) (a := p) rfl
    have h5 := ChiralDefect.ghost_odd (G := bulk α β) (o := o) (g := gauge) (h := 1) (a := q) rfl
    exact (GaugeTheory.anticommute h4 (h5.derivative 0)).trans (neg_one_smul ℂ _)
  rw [GaugeTheory.chernSimons]
  simp only [map_smul, map_sum, map_mul, h2]
  rw [← smul_neg, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show restrictOp (bulk α β) (cotangent 1 0 o) (GaugeTheory.ghost p) = c p from h1 0 p, h3,
    map_neg, smul_neg, hK.symm]

variable [LieModule ℂ L V] {K₀ K₁}
  (hw : (bulk α β).localClass (GaugeTheory.charge b e W) = 0) (h₀ : IsLevel K₀) (h₁ : IsLevel K₁)

include hw h₀ h₁

/-- **The vector field on an interface with chiral matter at which the level jumps**,
`[𝒬 E] ⊗ x² + ½ ∑ [∂c^p c^q] ⊗ ((K₁ - K₀)(b_p, b_q) k - Str(ρ(b_p) ρ(b_q)) ħ x²)` with the density
`E = -∑ b_i ρ(c)^i_j Y^j`. The first term is classical, the second one is the change of the level,
and the third one is the anomaly at one loop. -/
theorem gaugeInterface_eta : (Wall.eta one_pos (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
    (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β b ρ hρ hx hx')).val =
      (line (bulk α β) o).localClass ((chiralData β b ρ hρ).charge one_pos
        ((GaugeTheory.data b e hW hp).density_parity (by omega))
          (chiralData β b ρ hρ).density) ⊗ₜ[ℂ] (x * x) +
        ∑ p, ∑ q, levelClass β o p q ⊗ₜ[ℂ] ((2 : ℂ)⁻¹ • ((K₁ (b p) (b q) - K₀ (b p) (b q)) • k -
          superForm o ρ (b p) (b q) • (P.hbar * x ^ 2))) := by
  let D := GaugeTheory.data b e hW hp
  have hb : (bulk α β).Consistent D.density :=
    D.consistent le_rfl (GaugeTheory.charge_variation b e) hw
  have hb' : (bulk α β).Consistent (GaugeTheory.density b e W) := by
    rwa [← GaugeTheory.density_data b e hW hp]
  have hg : ChiralDefect.GaugeField (r := 0) (t := 0) (bulk α β) D.density b gauge := by
    rw [GaugeTheory.density_data]
    exact ChiralDefect.gaugeField_gauge (h := 1) (r := 0) (t := 0) (s := 1) b e hW hb'
  have hm : TreeCoupled (r := 0) (t := 0) (bulk α β) D.density (Set.range Sum.inl) := by
    rw [GaugeTheory.density_data]
    exact ChiralDefect.treeCoupled_gauge (h := 1) (r := 0) (t := 0) (s := 1) b e hW hb' subset_rfl
  have hδ : Wall.LettersFrom (Set.range Sum.inl) (chiralCoupling β b ρ hρ hx hx') :=
    Wall.lettersFrom_small (Wall.density_mem (line (bulk α β) o)
      ((chiralData β b ρ hρ).density_parity one_pos)
        (wordSpan_mono _ (fun _ _ h => h.2) (chiralData β b ρ hρ).density_word) hx)
  have e1 := eta_jump D (GaugeTheory.chernSimons_base b K₀ 0) (GaugeTheory.chernSimons_base b K₁ 0)
    (GaugeTheory.chernSimons_even b K₀ 0) (GaugeTheory.chernSimons_even b K₁ 0) hx hx' hk hk'
      (cotangent_compatible 1 0 o) one_pos hδ
  have e2 := chiralDefect_eta (r := 0) (s := 1) (B := Set.range Sum.inl) hg
    (fun a => ⟨.inl a, rfl⟩) hρ (zero_mem _) Homogeneous.zero one_pos hb hm P hx hx'
  rw [e1, FiniteCoupling.eta_ofSmall (cotangent_compatible 1 0 o) one_pos one_pos, map_sub, map_sub,
    restrict_chernSimons b h₁, restrict_chernSimons b h₀]
  refine (congrArg (_ + ·) e2).trans ?_
  have key (a s : α → α → ℂ) (k u : R) : ∑ p, ∑ q, levelClass β o p q ⊗ₜ[ℂ]
      ((2 : ℂ)⁻¹ • (a p q • k - s p q • u)) =
        (2 : ℂ)⁻¹ • ((∑ p, ∑ q, a p q • levelClass β o p q) ⊗ₜ[ℂ] k) -
          (2 : ℂ)⁻¹ • ((∑ p, ∑ q, s p q • levelClass β o p q) ⊗ₜ[ℂ] u) := by
    simp only [sum_tmul, ← smul_tmul', tmul_smul, tmul_sub, smul_sub, Finset.sum_sub_distrib,
      Finset.smul_sum]
  have final (Q X₀ X₁ Y : In (line (bulk α β) o).odd 1) :
      (-1 : ℂ) ^ (1 + 0) • (-((2 : ℂ)⁻¹ • X₁) - -((2 : ℂ)⁻¹ • X₀)) ⊗ₜ[ℂ] k +
        ((-1 : ℂ) ^ (1 + 0 + (0 + 1)) • Q ⊗ₜ[ℂ] (x * x) - (2 : ℂ)⁻¹ • Y ⊗ₜ[ℂ] (P.hbar * x ^ 2)) =
      Q ⊗ₜ[ℂ] (x * x) +
        ((2 : ℂ)⁻¹ • ((X₁ - X₀) ⊗ₜ[ℂ] k) - (2 : ℂ)⁻¹ • (Y ⊗ₜ[ℂ] (P.hbar * x ^ 2))) := by
    rw [show (-1 : ℂ) ^ (1 + 0 + (0 + 1)) = 1 by norm_num, show (-1 : ℂ) ^ (1 + 0) = -1 by norm_num]
    simp only [sub_tmul, neg_tmul, ← smul_tmul']
    module
  rw [key]
  simp only [sub_smul, Finset.sum_sub_distrib]
  exact final _ _ _ _

/-- **Chiral matter on an interface at which the level jumps.** Let `½ b[c, c] + b[c, X] + W`
define a gauge theory with matter on `ℂ × ℝ`, and let the level be `K₀ k` for `u < 0` and `K₁ k` for
`u > 0`. Couple the chiral fields on the interface `ℂ` to the gauge field by a linear map `ρ` from
`L` to the even matrices. This is a perturbative theory if and only if

* `x² = 0` or `ρ` is a representation, and
* `(K₁(y, z) - K₀(y, z)) k = Str(ρ(y) ρ(z)) ħ x²` for all `y` and `z` in `L`. -/
theorem gaugeInterface_iff : Wall.IsTheory (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
    (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β b ρ hρ hx hx') ↔
      (x * x = 0 ∨ ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧
        ∀ y z, (K₁ y z - K₀ y z) • k = superForm o ρ y z • (P.hbar * x ^ 2) := by
  let D := GaugeTheory.data b e hW hp
  let E := chiralData β b ρ hρ
  have hF := D.density_parity (H := 1+0) (T := 0+1) (by omega)
  have hb : (bulk α β).Consistent D.density :=
    D.consistent le_rfl (GaugeTheory.charge_variation b e) hw
  have hg : ChiralDefect.GaugeField (r := 0) (t := 0) (bulk α β) D.density b gauge := by
    rw [GaugeTheory.density_data]
    exact ChiralDefect.gaugeField_gauge (h := 1) (r := 0) (t := 0) (s := 1) b e hW
      (by rwa [← GaugeTheory.density_data b e hW hp])
  -- the characteristics are closed if and only if `ρ` is a representation
  have hr : (∀ i, E.charge one_pos hF (E.R i) = 0) ↔
      ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y :=
    ChiralDefect.current_closed_iff (h := 1) (r := 0) (t := 0) (s := 1) (B := Set.range Sum.inl) hg
      ρ (fun a => ⟨.inl a, rfl⟩) hρ (zero_mem _) Homogeneous.zero one_pos hF
  -- the couplings of the bulk
  have h2 {K : LinearMap.BilinForm ℂ L} (hK : IsLevel K) : bulkEta (cotangent_compatible _ _ _)
      (Defect.dim_pos one_pos) (gaugeCoupling b e hW hp hx hx' hk hk' K) = 0 := by
    refine (D.eta_add_potential_zero (GaugeTheory.chernSimons_base b K 0)
      (GaugeTheory.chernSimons_even b K 0) le_rfl (P.withLoop _) hx hx' hk hk'
        (GaugeTheory.charge_variation b e) hw).mpr ?_
    rw [show (bulk α β).localClass (D.charge (GaugeTheory.chernSimons b K 0)) = 0 from
      (congrArg _ (GaugeTheory.charge_chernSimons e hK.invariant 0)).trans
        (PairingData.localClass_derivative _ 0 _), zero_tmul]
  rw [Wall.isTheory_iff (cotangent_compatible _ _ _) (cotangent_compatible 1 0 o) one_pos,
    and_iff_right (h2 h₀), and_iff_right (h2 h₁), ← hr, Subtype.ext_iff,
    gaugeInterface_eta b e hW hp ρ hρ hx hx' hk hk' hw h₀ h₁]
  constructor
  · intro h0
    -- linear functions of the coefficients
    have h3 (f : Module.Dual ℂ R) : (∀ i, f (x * x) • E.charge one_pos hF (E.R i) = 0) ∧
        ∀ y z, f ((K₁ y z - K₀ y z) • k - superForm o ρ y z • (P.hbar * x ^ 2)) = 0 := by
      let B : LinearMap.BilinForm ℂ L := f k • (K₁ - K₀) - f (P.hbar * x ^ 2) • superForm o ρ
      have hB (y z : L) :
          f ((K₁ y z - K₀ y z) • k - superForm o ρ y z • (P.hbar * x ^ 2)) = B y z := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
          mul_comm (superForm o ρ y z)]
        rfl
      have h4 := (congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h0).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))
      simp only [map_add, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, hB]
        at h4
      have h5 : ∑ p, ∑ q, ((2 : ℂ)⁻¹ * B (b p) (b q)) •
          ((derivatives _ 1).D 0 (ChiralDefect.ghost (bulk α β) o gauge p) *
            ChiralDefect.ghost (bulk α β) o gauge q) ∈
              defectBase (bulk α β) o (Set.range Sum.inl) := by
        refine sum_mem fun p _ => sum_mem fun q _ => Subalgebra.smul_mem _ (mul_mem ?_
          (defectBase_bulk (B := Set.range Sum.inl) (gauge q) ⟨.inl q, rfl⟩ 0)) _
        rw [ChiralDefect.ghost, step]
        exact defectBase_bulk (B := Set.range Sum.inl) (gauge p) ⟨.inl p, rfl⟩ _
      obtain ⟨h6, h7⟩ := terms_independent E one_pos hF h5 (z := f (x * x)) (by
        rw [← h4]
        simp only [map_sum, map_smul]
        rfl)
      refine ⟨h6, fun y z => ?_⟩
      rw [show E.U = 0 from rfl, map_zero, smul_zero, zero_add] at h7
      simp only [map_sum, map_smul] at h7
      have h8 : B = 0 := b.ext fun p => b.ext fun q => (mul_eq_zero.mp
        (HolomorphicGauge.symmetric_class (line (bulk α β) o) (c := fun a => .inl (gauge a))
          (S := fun p q => (2 : ℂ)⁻¹ * B (b p) (b q)) (fun a a' h => by simpa using h)
            (fun _ => rfl) (fun p q => by
              simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, h₁.symm (b p),
                h₀.symm (b p), ChiralDefect.superTrace_comm (hρ (b p)),
                  ChiralDefect.superForm_apply]) h7 p q)).resolve_left (by norm_num)
      rw [hB, h8]
      rfl
    refine ⟨or_iff_not_imp_left.mpr fun h4 i => ?_, fun y z => sub_eq_zero.mp
      ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f => (h3 f).2 y z)⟩
    obtain ⟨f, hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp h4)
    exact (smul_eq_zero.mp ((h3 f).1 i)).resolve_left hf
  · rintro ⟨h3, h4⟩
    have h5 : (line (bulk α β) o).localClass (E.charge one_pos hF E.density) ⊗ₜ[ℂ] (x * x) = 0 := by
      rcases h3 with h3 | h3
      · rw [h3, tmul_zero]
      · rw [(E.class_zero_iff one_pos hF).mpr ⟨h3, by
          rw [show E.U = 0 from rfl, map_zero, map_zero]⟩, zero_tmul]
    simp only [h4, sub_self, smul_zero, tmul_zero, Finset.sum_const_zero, add_zero]
    exact h5

/-- **The jump of the level is the anomaly.** Let the chiral matter be in a representation `ρ`. The
interface is a perturbative theory if and only if `(K₁ - K₀) k` is the form `Str(ρ(y) ρ(z)) ħ x²`.
-/
theorem gaugeInterface_level_iff (hr : ∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) :
    Wall.IsTheory (gaugeCoupling b e hW hp hx hx' hk hk' K₀)
      (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β b ρ hρ hx hx') ↔
        ∀ y z, (K₁ y z - K₀ y z) • k = superForm o ρ y z • (P.hbar * x ^ 2) := by
  rw [gaugeInterface_iff b e hW hp ρ hρ hx hx' hk hk' hw h₀ h₁, and_iff_right (.inr hr)]

omit h₀ h₁ [Ring R] [Algebra ℂ R] in
/-- **The criterion for all parameters.** Let the levels be `K₀` for `u < 0` and `K₁` for `u > 0` in
units of `ħ x²`. The interface is a perturbative theory for all parameter algebras and all small
even `x` if and only if `ρ` is a representation and `K₁ - K₀` is the form `Str(ρ(y) ρ(z))`. -/
theorem gaugeInterface_all_iff (h₀ : IsLevel K₀) (h₁ : IsLevel K₁) :
    (∀ (R : Type) [Ring R] [Algebra ℂ R] (P : Parameters R) (x : R) (hx : x ∈ P.ideal)
      (hx' : P.parity x = x), Wall.IsTheory
        (gaugeCoupling b e hW hp hx hx' (unit_mem hx) (unit_even hx') K₀)
        (gaugeCoupling b e hW hp hx hx' (unit_mem hx) (unit_even hx') K₁)
          (chiralCoupling β b ρ hρ hx hx')) ↔
      (∀ y z, ρ ⁅y, z⁆ = ρ y * ρ z - ρ z * ρ y) ∧ K₁ - K₀ = superForm o ρ := by
  constructor
  · intro h
    have h3 := (gaugeInterface_iff b e hW hp ρ hρ (Parameters.coupling_mem 4) rfl _ _ hw h₀ h₁).mp
      (h _ (Parameters.truncated 4) _ (Parameters.coupling_mem 4) rfl)
    have h4 := HolomorphicGauge.parameter_ne_zero 1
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
    (gaugeCoupling b e hW hp hx hx' hk hk' K₁) (chiralCoupling β b (ChiralDefect.action m₀ m₁)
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
  (hw : (bulk α β).localClass (GaugeTheory.charge b e W) = 0) (N₀ N₁ : ℕ) {k₀ k₁ l₀ l₁ : ℂ}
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
        (gaugeCoupling b e hW hp hx hx' (unit_mem hx) (unit_even hx') (matrixForm k₀ l₀))
        (gaugeCoupling b e hW hp hx hx' (unit_mem hx) (unit_even hx') (matrixForm k₁ l₁))
          (chiralCoupling β b (flavors n N₀ N₁) (flavors_even N₀ N₁) hx hx')) ↔
      k₀ - k₁ = N₁ - N₀ ∧ l₀ = l₁ := by
  rw [gaugeInterface_all_iff b e hW hp _ _ hw (isLevel_matrixForm k₀ l₀) (isLevel_matrixForm k₁ l₁),
    and_iff_right (flavors_lie N₀ N₁), ← matrixForm_sub_iff N₀ N₁ hl, ← neg_sub, neg_eq_iff_eq_neg]

end GeneralLinear

end HTProof.Pairing.Examples.GaugeInterface
end

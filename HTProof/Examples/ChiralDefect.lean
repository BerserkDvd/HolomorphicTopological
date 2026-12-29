module

public import HTProof.Examples.ChernSimonsGhosts
public import HTProof.Examples.GaugeCurrents
public import HTProof.Examples.LocalOperator

/-!
# Holomorphic defects with chiral matter

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^s` with `r+s ≥ 1` and the
defect is `ℂ^h` with `h ≥ 1`, so there is no topological direction along the defect. The theory in
the bulk, with density `F`, contains a gauge field: odd fields `c^a`, for a basis `b_a` of a
finite-dimensional complex Lie algebra `L`, with the BRST variation `½ [c, c]`
(`ChiralDefect.GaugeField`). On the defect there are fields `Y^j` of parities `o(j)` and their
momenta `b_j`. (So `b_a`, `b_p`, `b_q` are vectors of `L`, and `b_i`, `b_j` are fields.) For `h = 1`
an even field and its momentum form a `βγ` system, an odd field and its momentum a `bc` system. The
density on the defect is

  `E = (-1)^(r+s) ∑ b_i ρ(c)^i_j Y^j + U`   (`ChiralDefect.density`)

with a linear map `ρ` from `L` to the matrices which preserve the parity, and a density `U` of the
parity of `h` in the fields `Y` and the restrictions of bulk fields, without momenta. It is assumed
that `F` defines a theory in the bulk, and that `TreeCoupled` holds: `s ≥ 2`, or the fields of the
bulk are of two types which are paired only with each other, no term of `F` has two fields of the
first type, and the gauge field and `U` have none. Then only graphs with a single edge join the bulk
to the defect in the vector field.

**Surface defects.** Let `h = 1`. Over every parameter algebra

  `defectEta (F ⊗ x) (E ⊗ x) = (-1)^d [𝒬 E] ⊗ x² - ½ ∑_(p,q) Str(ρ(b_p) ρ(b_q)) [∂c^p c^q] ⊗ ħ x²`

(`chiralDefect_eta`). Here `𝒬` is the total charge, `d` the dimension of the bulk, `∂` the
derivative along the defect, and `Str` the trace over the even fields minus the trace over the odd
ones. So `F` and `E` define a theory with a defect if and only if

* `ρ` is a representation of `L`,
* `𝒬 U` is a total derivative along the defect, up to a constant, and
* `Str(ρ(x) ρ(y)) = 0` for all `x` and `y` in `L`

(`chiralDefect_iff`). The first two conditions are those of the classical theory. The third one is
the cancellation of the anomaly at one loop, and there is no further condition. For even fields in a
representation `M₀`, odd fields in a representation `M₁` and `U = 0` the condition is that the trace
forms of `M₀` and `M₁` are equal (`chiralMatter_iff`, with the formula `chiralMatter_eta`). This is
applied to the following bulk theories.

* Gauge theories of BF type with any matter in the bulk (`gauge_chiralMatter`, for `s ≥ 1`), also
  with a superpotential or Chern–Simons terms (`gauge_chiralMatter_iff`).
* Theories of Chern–Simons type, for `s ≥ 2` (`chernSimons_chiralMatter`). For `(H,T) = (1,2)` this
  is four-dimensional Chern–Simons theory. For `L = gl_n` with `N₀` `βγ` systems and `N₁` `bc`
  systems in the fundamental representation the condition is `N₀ = N₁`
  (`chernSimons_chiralFlavors`, and `chiralFlavors_iff` for other bulk theories). So one `βγ`
  system does not define a theory (`chernSimons_chiral_single`).

Chiral fields with charges `q_j` under a one-dimensional `L` define a theory if and only if
`∑ (-1)^(o(j)) q_j² = 0` (`chiralCharges_iff`, and `chiralWeights_iff` for any `L`). So one field of
charge `q ≠ 0` does not define a theory (`chiralCharge_single`).

**Defects of any dimension `h ≥ 1`.** The criterion is the same, with the third condition replaced
by `Z = 0` for the class `Z` of the terms with one loop (`holomorphicDefect_iff`, with
`ChiralDefect.loopClass`). This condition is satisfied if `Str(ρ(x_0) ⋯ ρ(x_h))` changes its sign
when the order of the `x_k` is reversed (`holomorphicDefect`, `holomorphicMatter`, and for the bulk
theories above `gauge_holomorphicMatter` and `chernSimons_holomorphicMatter`). For `h = 2` this is
the condition `Tr_(M₀)(x³) = Tr_(M₁)(x³)` on the cubic anomaly (`holomorphicMatter_cubic`). For `h`
even it holds if `M₀` and `M₁` are self-dual (`holomorphicMatter_selfdual`), and for every `h` if
`M₀ = M₁` (`holomorphicMatter_pair`). For `h ≥ 2` it is not proved that it is necessary. More
generally let `E = (-1)^(r+s) ∑ b_i R^i + U`, where `R^i` and `U` contain no momenta. Then the
conditions are `𝒬 R^i = 0` for all `i`, the same condition on `U`, and that the terms with one loop
cancel (`ChiralDefect.MomentumWords.consistent_iff` in `MomentumWords.lean`).

**Interpretation.** None of this is formalized.

* The operators `J_a = ∑ b_i ρ(b_a)^i_j Y^j` are currents in the chiral algebra of the free fields
  on the surface, and `Str(ρ(x) ρ(y))` is their level, up to a sign. The theorem says that they can
  be coupled to a gauge field of the bulk if and only if the level is zero.
* For `βγ` systems in a representation, with a background gauge field on the same `ℂ^h`,
  Gwilliam–Williams (arXiv:1810.06534, Propositions 1.25 and 3.9) prove for every `h` that the
  anomaly is a nonzero multiple of the class given by `Tr(x^(h+1))`, and that among the local
  cocycles which are invariant under `U(h)` and holomorphic translations this class is zero only if
  the trace is.
* For `(H,T) = (1,1)` BF theory is the twist of three-dimensional `N=2` gauge theory
  (`GaugeTheory.lean`). The fields on the defect are those of the holomorphic twist of chiral
  multiplets in `M₀` and Fermi multiplets in `M₁` with `N=(0,2)` supersymmetry on a surface, and the
  condition is the cancellation of their gauge anomaly. In the same way `(H,T) = (2,1)`, `h = 2` is
  five-dimensional gauge theory with four-dimensional chiral multiplets on a wall.
* In four-dimensional Chern–Simons theory the defect is the holomorphic plane, at a point of the
  topological plane. The anomaly of these defects is in Khan (arXiv:2209.07387, sections 2.2 and
  3.2). There the framing anomaly of the bulk on a curved topological plane can cancel it at the
  critical level. Here the space is flat. For chiral fermions on a surface in a five-dimensional
  non-commutative gauge theory the anomaly was computed by Costello (arXiv:1610.04144, sections 12.1
  to 12.5). There a background of the gauge field of the bulk cancels it, that of a 't Hooft
  operator on the surface. The chiral and antichiral surface defects of Costello–Yamazaki
  (arXiv:1908.02289, section 4) are along the topological plane, and are not covered here.

**Not covered.** Several defects, for which the anomalies of different defects could cancel each
other. Densities which are not linear in the momenta of the defect. Explicit terms with one loop for
couplings `b_i R^i` with other `R^i` than `ρ(c) Y`. Theories of Chern–Simons type with `s ≤ 1`,
where other graphs can join the bulk to the defect. Walls at which the gauge field jumps. Interfaces
at which a Chern–Simons level jumps, where the difference of the levels cancels the anomaly, are in
`GaugeInterface.lean`, and levels which depend on the position in any normal directions are in
`SourcedLevel.lean`.

**The proofs.** The terms with one loop are computed in `MomentumWords.lean` and `ChiralLoops.lean`,
and the terms without loops, which give the condition that `ρ` is a representation, in
`GaugeCurrents.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct Defect.Intrinsic
open scoped Classical

namespace ChiralDefect

section Modules

variable {β₀ β₁ : Type} {L M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M₀]
  [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀] [AddCommGroup M₁] [Module ℂ M₁]
  [LieRingModule L M₁] [LieModule ℂ L M₁] [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀)
  (m₁ : Module.Basis β₁ ℂ M₁)

/-- The parities of the fields with values in `M₀ ⊕ M₁`: even for `M₀` and odd for `M₁`. -/
abbrev parity (β₀ β₁ : Type) : β₀ ⊕ β₁ → Bool := Sum.isRight

/-- The matrices of the action of `L` on `M₀ ⊕ M₁`. -/
def action : L →ₗ[ℂ] Matrix (β₀ ⊕ β₁) (β₀ ⊕ β₁) ℂ where
  toFun x := Matrix.fromBlocks (LinearMap.toMatrix m₀ m₀ (LieModule.toEnd ℂ L M₀ x)) 0 0
    (LinearMap.toMatrix m₁ m₁ (LieModule.toEnd ℂ L M₁ x))
  map_add' x y := by simp only [map_add, Matrix.fromBlocks_add, add_zero]
  map_smul' c x := by simp only [map_smul, Matrix.fromBlocks_smul, smul_zero, RingHom.id_apply]

theorem action_apply (x : L) : action m₀ m₁ x = Matrix.fromBlocks
    (LinearMap.toMatrix m₀ m₀ (LieModule.toEnd ℂ L M₀ x)) 0 0
      (LinearMap.toMatrix m₁ m₁ (LieModule.toEnd ℂ L M₁ x)) := rfl

/-- The action preserves the parity. -/
theorem action_even (x : L) (i j : β₀ ⊕ β₁) (h : action m₀ m₁ x i j ≠ 0) :
    parity β₀ β₁ i = parity β₀ β₁ j := by
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · exact absurd rfl h
  · exact absurd rfl h
  · rfl

theorem action_lie (x y : L) : action m₀ m₁ ⁅x, y⁆ =
    action m₀ m₁ x * action m₀ m₁ y - action m₀ m₁ y * action m₀ m₁ x := by
  simp only [action_apply, Matrix.fromBlocks_multiply, LieHom.map_lie, Ring.lie_def, map_sub,
    LinearMap.toMatrix_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

variable (M₀ M₁) in
/-- The difference `Tr_(M₀)(x_1 ⋯ x_n) - Tr_(M₁)(x_1 ⋯ x_n)` of the traces of a product. -/
def traceDifference {n : ℕ} (x : Fin n → L) : ℂ :=
  LinearMap.trace ℂ M₀ (List.ofFn fun k => LieModule.toEnd ℂ L M₀ (x k)).prod -
    LinearMap.trace ℂ M₁ (List.ofFn fun k => LieModule.toEnd ℂ L M₁ (x k)).prod

/-- The supertrace of a product of elements of `L` on `M₀ ⊕ M₁` is the difference of the traces. -/
theorem superTrace_action {n : ℕ} {dec : DecidableEq (β₀ ⊕ β₁)} (x : Fin n → L) :
    superTrace (parity β₀ β₁) (List.ofFn fun k => action m₀ m₁ (x k)).prod =
      traceDifference M₀ M₁ x := by
  obtain rfl : dec = instDecidableEqSum := Subsingleton.elim _ _
  have h (l : List L) : (l.map fun x => action m₀ m₁ x).prod = Matrix.fromBlocks
      (l.map fun x => LinearMap.toMatrix m₀ m₀ (LieModule.toEnd ℂ L M₀ x)).prod 0 0
        (l.map fun x => LinearMap.toMatrix m₁ m₁ (LieModule.toEnd ℂ L M₁ x)).prod := by
    induction l with
    | nil => exact Matrix.fromBlocks_one.symm
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ih, action_apply, Matrix.fromBlocks_multiply]
      simp
  have h1 := h (List.ofFn x)
  simp only [List.map_ofFn, Function.comp_def] at h1
  rw [h1, superTrace_blocks]
  exact congrArg₂ (· - ·) (HolomorphicGauge.trace_matrix m₀ _) (HolomorphicGauge.trace_matrix m₁ _)

/-- On `M₀ ⊕ M₁` the form `Str(x y)` is the difference of the trace forms. -/
theorem superForm_action : superForm (parity β₀ β₁) (action m₀ m₁) =
    LieModule.traceForm ℂ L M₀ - LieModule.traceForm ℂ L M₁ := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h := superTrace_action (dec := instDecidableEqSum) m₀ m₁ ![x, y]
  simp only [traceDifference, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  exact h

variable {ι α : Type} {h t r s : ℕ} [Fintype α] (G : PairingData ι (h + r) (t + s))
  (g : α → Jet ι r) (b : Module.Basis α ℂ L)

/-- **The density of the matter on the defect** in the representation `M₀ ⊕ M₁`,
`(-1)^(r+s) (∑ b_i [c, Y]^i + ∑ b'_i [c, Y']^i)`, with even fields `Y` in `M₀` and odd fields `Y'`
in `M₁`. -/
def matterDensity : Alg (line G (parity β₀ β₁)).odd h := (-1 : ℂ) ^ (r + s) •
  (∑ i, momentum G _ (.inl i) * GaugeTheory.bracket b m₀ (ghost G _ g) (matter G _ ∘ .inl) i +
    ∑ i, momentum G _ (.inr i) * GaugeTheory.bracket b m₁ (ghost G _ g) (matter G _ ∘ .inr) i)

theorem density_action : density G (parity β₀ β₁) g (fun a => action m₀ m₁ (b a)) 0 =
    matterDensity m₀ m₁ G g b := by
  have h1 (x : L) (i j : β₀) : action m₀ m₁ x (.inl i) (.inl j) = m₀.repr ⁅x, m₀ j⁆ i :=
    LinearMap.toMatrix_apply _ _ _ _ _
  have h2 (x : L) (i j : β₁) : action m₀ m₁ x (.inr i) (.inr j) = m₁.repr ⁅x, m₁ j⁆ i :=
    LinearMap.toMatrix_apply _ _ _ _ _
  have h3 (x : L) (i : β₀) (j : β₁) : action m₀ m₁ x (.inl i) (.inr j) = 0 := rfl
  have h4 (x : L) (i : β₁) (j : β₀) : action m₀ m₁ x (.inr i) (.inl j) = 0 := rfl
  simp only [density, matterDensity, add_zero, Fintype.sum_sum_type, h1, h2, h3, h4, zero_smul,
    Finset.sum_const_zero, zero_add]
  rfl

theorem matterDensity_parity (hg : ∀ a, G.odd (g a).1 = true) (hd : 0 < h + t) :
    Homogeneous (line G (parity β₀ β₁)).odd (h + t) (matterDensity m₀ m₁ G g b) := by
  rw [← density_action]
  exact (data (B := Set.univ) hg (fun _ => trivial) (fun a => action_even m₀ m₁ (b a)) (zero_mem _)
    Homogeneous.zero).density_parity hd

end Modules

section Bulk

variable {α : Type} {h t r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]

section Gauge

variable {β : Type} [Fintype β] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
  (b : Module.Basis α ℂ L) (e : Module.Basis β ℂ V)
  {W : Alg (cotangentOdd (h + r) (t + s) (GaugeTheory.parity α β)) (h + r)}
  (hW : W ∈ baseJets (h + r) (t + s) (GaugeTheory.parity α β))
  (hB : (cotangent (h + r) (t + s) (GaugeTheory.parity α β)).Consistent
    (GaugeTheory.density b e W))

include hW hB

/-- The ghosts of a gauge theory of BF type are a gauge field. -/
theorem gaugeField_gauge :
    GaugeField (cotangent (h + r) (t + s) (GaugeTheory.parity α β)) (GaugeTheory.density b e W) b
      fun a => (.inl (.inl a), 0) := gaugeField_ghosts (LocalOperator.gauge_ghosts b e hW hB)

/-- A gauge theory of BF type and a defect on which there are no momenta of the bulk satisfy the
condition `TreeCoupled`. So only graphs with a single edge join the bulk to the defect in the vector
field. -/
theorem treeCoupled_gauge {B : Set ((α ⊕ β) ⊕ (α ⊕ β))} (hB' : B ⊆ Set.range Sum.inl) :
    TreeCoupled (cotangent (h + r) (t + s) (GaugeTheory.parity α β)) (GaugeTheory.density b e W)
      B := by
  rw [← GaugeTheory.density_data b e hW (GaugeTheory.extra_parity b e hB)]
  exact treeCoupled_density _ hB'

end Gauge

/-- The fields of a theory of Chern–Simons type are a gauge field. -/
theorem gaugeField_chernSimons {A : LinearMap.BilinForm ℂ L} (ho : Odd (h + r + (t + s)))
    (hA : A.Nondegenerate) (hs : A.IsSymm) (hi : ∀ x y z, A ⁅x, y⁆ z = A x ⁅y, z⁆)
    (b : Module.Basis α ℂ L) : GaugeField (ChernSimons.free ho hA b)
      (ChernSimons.density (h + r) A b) b fun a => (a, 0) :=
  gaugeField_ghosts (LocalOperator.chernSimons_ghosts ho hA hs hi b)

end Bulk

end ChiralDefect

open ChiralDefect

section Matrices

variable {ι α κ : Type} {h r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]
  [Fintype ι] [Fintype κ]

section Holomorphic

variable {G : PairingData ι (h + r) (0 + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) {o : κ → Bool} {B : Set ι}
  {ρ : L →ₗ[ℂ] Matrix κ κ ℂ} (hB : ∀ a, (g a).1 ∈ B) (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)
  {U : Alg (line G o).odd h} (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (h + 0) U) (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F B)

include hh hm

/-- **The criterion for a holomorphic defect of any dimension.** Let the density `F` define a theory
in the bulk with a gauge field, and let `TreeCoupled` hold. Then `F` and `(-1)^(r+s) ∑ b ρ(c) Y + U`
define a theory with a defect if and only if `ρ` is a representation of `L`, `𝒬 U` is a total
derivative along the defect, up to a constant, and the terms with one loop cancel. -/
theorem holomorphicDefect_iff :
    Consistent G (cotangent h 0 o) F (density G o g (fun a => ρ (b a)) U) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (line G o).localClass
        ((data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hb.homogeneous U) = 0 ∧
          loopClass G o g (fun a => ρ (b a)) = 0 := by
  have hs : ((-1 : ℂ) ^ (r + s)) ^ (h + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  refine ((gaugeWords hg.odd hB (fun a => hρ (b a)) hU hp hh).consistent_iff hh hc hb hm).trans ?_
  rw [gaugeWords_loops, smul_eq_zero_iff_right hs,
    ← current_closed_iff hg ρ hB hρ hU hp hc hb.homogeneous]
  rfl

/-- **Holomorphic defects of any dimension.** Let the bulk be as in `holomorphicDefect_iff`. Let `ρ`
be a representation of `L` by even matrices and `𝒬 U` a total derivative along the defect, up to a
constant. For `x_0, …, x_h ∈ L` let the supertrace of `ρ(x_0) ⋯ ρ(x_h)` change its sign when the
order of the `x_k` is reversed. Then `F` and `(-1)^(r+s) ∑ b ρ(c) Y + U` define a theory with a
defect. -/
theorem holomorphicDefect (hr : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hQ : (line G o).localClass
      ((data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hb.homogeneous U) = 0)
    (hD : ∀ x : Fin (h + 1) → L, superTrace o (List.ofFn fun k => ρ (x k)).prod +
      superTrace o (List.ofFn fun k => ρ (x k.rev)).prod = 0) :
    Consistent G (cotangent h 0 o) F (density G o g (fun a => ρ (b a)) U) :=
  (holomorphicDefect_iff hg hB hρ hU hp hh hc hb hm).mpr
    ⟨hr, hQ, loopClass_zero hg.odd (fun a => hρ (b a)) hh fun a => hD (b ∘ a)⟩

end Holomorphic

section Chiral

variable {G : PairingData ι (1 + r) (0 + s)} {F : Alg G.odd (1 + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) {o : κ → Bool} {B : Set ι}
  {ρ : L →ₗ[ℂ] Matrix κ κ ℂ} (hB : ∀ a, (g a).1 ∈ B) (hρ : ∀ x i j, ρ x i j ≠ 0 → o i = o j)
  {U : Alg (line G o).odd 1} (hU : U ∈ defectBase G o B)
  (hp : Homogeneous (line G o).odd (1 + 0) U) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F B)

include hm

/-- **The vector field on a holomorphic surface defect.** Let the density `F` define a theory in the
bulk with a gauge field, and let `TreeCoupled` hold. For any linear map `ρ` from `L` to the even
matrices,

  `defectEta (F ⊗ x) (E ⊗ x) = (-1)^d [𝒬 E] ⊗ x² - ½ ∑ Str(ρ(b_p) ρ(b_q)) [∂c^p c^q] ⊗ ħ x²`,

where `E` is the density `(-1)^(r+s) ∑ b ρ(c) Y + U`, `𝒬` the total charge and `d` the dimension of
the bulk. -/
theorem chiralDefect_eta {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    (defectEta (cotangent_compatible 1 0 o) one_pos hc (G.coupling P hb.homogeneous hx hx')
      ((line G o).coupling P
        ((data hg.odd hB (fun a => hρ (b a)) hU hp).density_parity one_pos) hx hx')).val =
      (-1 : ℂ) ^ (1 + r + (0 + s)) • (line G o).localClass ((data hg.odd hB (fun a => hρ (b a)) hU
        hp).charge hc hb.homogeneous (density G o g (fun a => ρ (b a)) U)) ⊗ₜ[ℂ] (x * x) -
          (2 : ℂ)⁻¹ • (∑ p, ∑ q, superForm o ρ (b p) (b q) • (line G o).localClass
            ((derivatives _ 1).D 0 (ghost G o g p) * ghost G o g q)) ⊗ₜ[ℂ] (P.hbar * x ^ 2) := by
  have h1 : ((1 + 1).factorial : ℂ)⁻¹ * PairingData.loopSign 1 = (2 : ℂ)⁻¹ := by
    rw [PairingData.loopSign]
    norm_num
  have h2 : ((-1 : ℂ) ^ (r + s)) ^ (1 + 1) = 1 := by
    rw [← pow_mul, mul_comm (r + s), pow_mul, neg_one_sq, one_pow]
  refine ((gaugeWords hg.odd hB (fun a => hρ (b a)) hU hp one_pos).eta one_pos hc hb.homogeneous
    hb.compatible hm P hx hx').trans ?_
  rw [gaugeWords_loops, h1, h2, one_smul, loopClass_one hg.odd fun a => hρ (b a), neg_tmul,
    smul_neg, ← sub_eq_add_neg]
  rfl

/-- **The criterion for a holomorphic surface defect.** Let the density `F` define a theory in the
bulk with a gauge field, and let `TreeCoupled` hold. Then `F` and `(-1)^(r+s) ∑ b ρ(c) Y + U` define
a theory with a defect if and only if `ρ` is a representation of `L`, `𝒬 U` is a total derivative
along the defect, up to a constant, and `Str(ρ(x) ρ(y)) = 0` for all `x` and `y` in `L`. -/
theorem chiralDefect_iff :
    Consistent G (cotangent 1 0 o) F (density G o g (fun a => ρ (b a)) U) ↔
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ (line G o).localClass
        ((data hg.odd hB (fun a => hρ (b a)) hU hp).charge hc hb.homogeneous U) = 0 ∧
          superForm o ρ = 0 := by
  rw [holomorphicDefect_iff hg hB hρ hU hp one_pos hc hb hm, loopClass_one hg.odd fun a => hρ (b a)]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have hi : Function.Injective fun a => (.inl (g a) : Label ι (κ ⊕ κ) r) :=
      Sum.inl_injective.comp hg.injective
    exact b.ext fun p => b.ext fun q =>
      HolomorphicGauge.symmetric_class (line G o) hi (fun a => hg.odd a)
      (fun p q => superTrace_comm (hρ (b p))) (neg_eq_zero.mp h) p q
  · have h1 (p q : α) : superTrace o (ρ (b p) * ρ (b q)) = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun h (b p)) (b q)
    simp only [h1, zero_smul, Finset.sum_const_zero, neg_zero]

end Chiral

end Matrices

section Matter

variable {ι α β₀ β₁ : Type} {h r s : ℕ} {L M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀]
  [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype ι] [Fintype α] [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀)
  (m₁ : Module.Basis β₁ ℂ M₁)

section Holomorphic

variable {G : PairingData ι (h + r) (0 + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F (Set.range fun a => (g a).1))

include hg hh hc hb hm

/-- **Holomorphic defects with matter.** Let the density `F` define a theory in the bulk with a
gauge field, and let `TreeCoupled` hold. Let the matter on the defect have even fields in `M₀` and
odd fields in `M₁`. For `x_0, …, x_h ∈ L` let `Tr_(M₀)(x_0 ⋯ x_h) - Tr_(M₁)(x_0 ⋯ x_h)` change its
sign when the order of the `x_k` is reversed. Then the bulk and the matter on the defect define a
theory with a defect. -/
theorem holomorphicMatter (hD : ∀ x : Fin (h + 1) → L,
    traceDifference M₀ M₁ x + traceDifference M₀ M₁ (x ∘ Fin.rev) = 0) :
    Consistent G (cotangent h 0 (parity β₀ β₁)) F (matterDensity m₀ m₁ G g b) := by
  rw [← density_action]
  refine holomorphicDefect hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩)
    (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hh hc hb hm (action_lie m₀ m₁)
    (by rw [map_zero, map_zero]) fun x => ?_
  exact (congrArg₂ (· + ·) (superTrace_action m₀ m₁ x) (superTrace_action m₀ m₁ _)).trans (hD x)

end Holomorphic

section Chiral

variable {G : PairingData ι (1 + r) (0 + s)} {F : Alg G.odd (1 + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F (Set.range fun a => (g a).1))

include hg hc hb hm

/-- **Holomorphic surface defects with chiral matter.** Let the density `F` define a theory in the
bulk with a gauge field, and let `TreeCoupled` hold for the defect `ℂ`. Let the matter on the defect
have even fields in `M₀` and odd fields in `M₁`. The bulk and the matter on the defect define a
theory with a defect if and only if the trace forms of `M₀` and `M₁` are equal. -/
theorem chiralMatter_iff : Consistent G (cotangent 1 0 (parity β₀ β₁)) F
    (matterDensity m₀ m₁ G g b) ↔ LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ := by
  rw [← density_action, chiralDefect_iff hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩)
    (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hc hb hm, superForm_action, sub_eq_zero,
    and_iff_right (action_lie m₀ m₁), map_zero, map_zero, and_iff_right rfl]

/-- **The anomaly of chiral matter on a surface defect.** Let the bulk be as in `chiralMatter_iff`.
For matter with even fields in `M₀` and odd fields in `M₁` the vector field on the defect is
`-½ ∑ (Tr_(M₀)(b_p b_q) - Tr_(M₁)(b_p b_q)) [∂c^p c^q] ⊗ ħ x²`. -/
theorem chiralMatter_eta {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R}
    (hx : x ∈ P.ideal) (hx' : P.parity x = x) :
    (defectEta (cotangent_compatible 1 0 _) one_pos hc (G.coupling P hb.homogeneous hx hx')
      ((line G (parity β₀ β₁)).coupling P (matterDensity_parity m₀ m₁ G g b hg.odd one_pos)
        hx hx')).val =
      -((2 : ℂ)⁻¹ • (∑ p, ∑ q, (LieModule.traceForm ℂ L M₀ (b p) (b q) -
        LieModule.traceForm ℂ L M₁ (b p) (b q)) • (line G (parity β₀ β₁)).localClass
          ((derivatives _ 1).D 0 (ghost G _ g p) * ghost G _ g q)) ⊗ₜ[ℂ] (P.hbar * x ^ 2)) := by
  have key {E : Alg (line G (parity β₀ β₁)).odd 1} (hE : Homogeneous _ (1 + 0) E)
      (h : density G (parity β₀ β₁) g (fun a => action m₀ m₁ (b a)) 0 = E) :
      (defectEta (cotangent_compatible 1 0 _) one_pos hc (G.coupling P hb.homogeneous hx hx')
        ((line G (parity β₀ β₁)).coupling P hE hx hx')).val =
      -((2 : ℂ)⁻¹ • (∑ p, ∑ q, (LieModule.traceForm ℂ L M₀ (b p) (b q) -
        LieModule.traceForm ℂ L M₁ (b p) (b q)) • (line G (parity β₀ β₁)).localClass
          ((derivatives _ 1).D 0 (ghost G _ g p) * ghost G _ g q)) ⊗ₜ[ℂ] (P.hbar * x ^ 2)) := by
    subst h
    have hB (a : α) : (g a).1 ∈ Set.range fun a => (g a).1 := ⟨a, rfl⟩
    have h0 := (DefectData.class_zero_iff _ hc hb.homogeneous).mpr
      ⟨(current_closed_iff hg (action m₀ m₁) hB (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hc
        hb.homogeneous).mpr (action_lie m₀ m₁), (congrArg _ (map_zero _)).trans (map_zero _)⟩
    refine (chiralDefect_eta hg hB (action_even m₀ m₁) (zero_mem _) Homogeneous.zero hc hb hm P hx
      hx').trans ?_
    rw [← data_density hg.odd hB (fun a => action_even m₀ m₁ (b a)) (zero_mem _) Homogeneous.zero,
      h0, zero_tmul, smul_zero, superForm_action, zero_sub]
    rfl
  exact key _ (density_action m₀ m₁ G g b)

end Chiral

end Matter

section Traces

variable {ι α β₀ β₁ : Type} {h r s : ℕ} {L M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀]
  [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype ι] [Fintype α] [Fintype β₀] [Fintype β₁] (m₀ : Module.Basis β₀ ℂ M₀)
  (m₁ : Module.Basis β₁ ℂ M₁)

section Holomorphic

variable {G : PairingData ι (h + r) (0 + s)} {F : Alg G.odd (h + r)} {b : Module.Basis α ℂ L}
  {g : α → Jet ι r} (hg : GaugeField G F b g) (hh : 0 < h) (hc : 0 < r + s) (hb : G.Consistent F)
  (hm : TreeCoupled G F (Set.range fun a => (g a).1))

include hg hh hc hb hm

/-- **Matter in pairs.** Let the bulk be as in `holomorphicMatter`. Even and odd fields in the same
representation define a theory with a holomorphic defect of any dimension `h ≥ 1`. -/
theorem holomorphicMatter_pair (m₀' : Module.Basis β₁ ℂ M₀) :
    Consistent G (cotangent h 0 (parity β₀ β₁)) F (matterDensity m₀ m₀' G g b) :=
  holomorphicMatter m₀ m₀' hg hh hc hb hm fun x => by simp [traceDifference]

/-- **Self-dual matter.** Let the bulk be as in `holomorphicMatter`. Let `h` be even, and let `M₀`
and `M₁` have nondegenerate invariant bilinear forms. Then the matter defines a theory with a
holomorphic defect of dimension `h`. -/
theorem holomorphicMatter_selfdual (he : Even h) {K₀ : LinearMap.BilinForm ℂ M₀}
    (h₀ : K₀.Nondegenerate) (h₀' : ∀ (x : L) (v w : M₀), K₀ ⁅x, v⁆ w = -K₀ v ⁅x, w⁆)
    {K₁ : LinearMap.BilinForm ℂ M₁} (h₁ : K₁.Nondegenerate)
    (h₁' : ∀ (x : L) (v w : M₁), K₁ ⁅x, v⁆ w = -K₁ v ⁅x, w⁆) :
    Consistent G (cotangent h 0 (parity β₀ β₁)) F (matterDensity m₀ m₁ G g b) := by
  have := m₀.finiteDimensional_of_finite
  have := m₁.finiteDimensional_of_finite
  refine holomorphicMatter m₀ m₁ hg hh hc hb hm fun x => ?_
  have h2 := HolomorphicGauge.trace_antisymmetric h₀ (fun k => LieModule.toEnd ℂ L M₀ (x k))
    fun k => h₀' (x k)
  have h3 := HolomorphicGauge.trace_antisymmetric h₁ (fun k => LieModule.toEnd ℂ L M₁ (x k))
    fun k => h₁' (x k)
  rw [he.add_one.neg_one_pow] at h2 h3
  simp only [traceDifference, Function.comp_def] at h2 h3 ⊢
  linear_combination h2 - h3

end Holomorphic

/-- **The cubic anomaly.** Let the bulk be as in `holomorphicMatter`. For a holomorphic defect of
dimension two let `Tr_(M₀)(x³) = Tr_(M₁)(x³)` for all `x ∈ L`. Then the matter defines a theory with
a defect. -/
theorem holomorphicMatter_cubic {G : PairingData ι (2 + r) (0 + s)} {F : Alg G.odd (2 + r)}
    {b : Module.Basis α ℂ L} {g : α → Jet ι r} (hg : GaugeField G F b g) (hc : 0 < r + s)
    (hb : G.Consistent F) (hm : TreeCoupled G F (Set.range fun a => (g a).1))
    (h : ∀ x : L, LinearMap.trace ℂ M₀ (LieModule.toEnd ℂ L M₀ x ^ 3) =
      LinearMap.trace ℂ M₁ (LieModule.toEnd ℂ L M₁ x ^ 3)) :
    Consistent G (cotangent 2 0 (parity β₀ β₁)) F (matterDensity m₀ m₁ G g b) := by
  refine holomorphicMatter m₀ m₁ hg two_pos hc hb hm fun x => ?_
  have h1 := HolomorphicGauge.trace_polarize (LieModule.toEnd ℂ L M₀ (x 0))
    (LieModule.toEnd ℂ L M₀ (x 1)) (LieModule.toEnd ℂ L M₀ (x 2))
  have h2 := HolomorphicGauge.trace_polarize (LieModule.toEnd ℂ L M₁ (x 0))
    (LieModule.toEnd ℂ L M₁ (x 1)) (LieModule.toEnd ℂ L M₁ (x 2))
  simp only [← map_add (LieModule.toEnd ℂ L M₁)] at h2
  simp only [← map_add (LieModule.toEnd ℂ L M₀), h] at h1
  let A₀ := LieModule.toEnd ℂ L M₀
  let A₁ := LieModule.toEnd ℂ L M₁
  have h3 (y : Fin 3 → L) : traceDifference M₀ M₁ y =
      LinearMap.trace ℂ M₀ (A₀ (y 0) * A₀ (y 1) * A₀ (y 2)) -
        LinearMap.trace ℂ M₁ (A₁ (y 0) * A₁ (y 1) * A₁ (y 2)) := by
    simp [A₀, A₁, traceDifference, List.ofFn_succ, mul_assoc]
  refine (congrArg₂ (· + ·) (h3 x) (h3 (x ∘ Fin.rev))).trans ?_
  change _ - _ + (LinearMap.trace ℂ M₀ (A₀ (x 2) * A₀ (x 1) * A₀ (x 0)) -
    LinearMap.trace ℂ M₁ (A₁ (x 2) * A₁ (x 1) * A₁ (x 0))) = 0
  linear_combination (3 : ℂ)⁻¹ * h1 - (3 : ℂ)⁻¹ * h2

end Traces

section Bulk

variable {α β β₀ β₁ : Type} {h r s : ℕ} {L V M₀ M₁ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup M₀] [Module ℂ M₀] [LieRingModule L M₀] [LieModule ℂ L M₀]
  [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule L M₁] [LieModule ℂ L M₁]
  [Fintype α] [Fintype β] [Fintype β₀] [Fintype β₁] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V) (m₀ : Module.Basis β₀ ℂ M₀) (m₁ : Module.Basis β₁ ℂ M₁)

omit [Fintype α] [Fintype β] in
theorem ChiralDefect.ghosts_base :
    (Set.range fun a : α => ((.inl (.inl a), 0) : Jet ((α ⊕ β) ⊕ (α ⊕ β)) r).1) ⊆
      Set.range Sum.inl := by
  rintro _ ⟨a, rfl⟩
  exact ⟨.inl a, rfl⟩

omit [LieModule ℂ L V] in
/-- **Gauge theories of BF type with chiral matter on a surface defect.** Let the density
`½ b[c, c] + b[c, X] + W` define a theory in the bulk, for example as in `gauge_iff`. It defines a
theory with chiral matter in `M₀` and `M₁` on the defect `ℂ` if and only if the trace forms of `M₀`
and `M₁` are equal. -/
theorem gauge_chiralMatter_iff (hc : 0 < r + s)
    {W : Alg (cotangentOdd (1 + r) (0 + s) (GaugeTheory.parity α β)) (1 + r)}
    (hW : W ∈ baseJets (1 + r) (0 + s) (GaugeTheory.parity α β))
    (hb : (cotangent (1 + r) (0 + s) (GaugeTheory.parity α β)).Consistent
      (GaugeTheory.density b e W)) :
    Consistent (cotangent (1 + r) (0 + s) (GaugeTheory.parity α β)) (cotangent 1 0 (parity β₀ β₁))
      (GaugeTheory.density b e W) (matterDensity m₀ m₁ _ (fun a => (.inl (.inl a), 0)) b) ↔
        LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ :=
  chiralMatter_iff m₀ m₁ (gaugeField_gauge b e hW hb) hc hb
    (treeCoupled_gauge b e hW hb ghosts_base)

/-- **BF theory with matter in the bulk and chiral matter on a surface defect.** Let there be a
topological direction normal to the defect. The density `½ b[c, c] + b[c, X]` defines a theory with
chiral matter in `M₀` and `M₁` on the defect `ℂ` if and only if the trace forms of `M₀` and `M₁` are
equal. -/
theorem gauge_chiralMatter (hs : 1 ≤ s) :
    Consistent (cotangent (1 + r) (0 + s) (GaugeTheory.parity α β)) (cotangent 1 0 (parity β₀ β₁))
      (GaugeTheory.density b e 0) (matterDensity m₀ m₁ _ (fun a => (.inl (.inl a), 0)) b) ↔
        LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ :=
  gauge_chiralMatter_iff b e m₀ m₁ (by omega) (zero_mem _) (gauge_matter b e (by omega))

omit [LieModule ℂ L V] in
/-- **Gauge theories of BF type with matter on a holomorphic defect** of any dimension `h ≥ 1`. Let
the density `½ b[c, c] + b[c, X] + W` define a theory in the bulk. It defines a theory with matter
in `M₀` and `M₁` on the defect `ℂ^h` if `Tr_(M₀)(x_0 ⋯ x_h) - Tr_(M₁)(x_0 ⋯ x_h)` changes its sign
when the order of the `x_k` is reversed. -/
theorem gauge_holomorphicMatter (hh : 0 < h) (hc : 0 < r + s)
    {W : Alg (cotangentOdd (h + r) (0 + s) (GaugeTheory.parity α β)) (h + r)}
    (hW : W ∈ baseJets (h + r) (0 + s) (GaugeTheory.parity α β))
    (hb : (cotangent (h + r) (0 + s) (GaugeTheory.parity α β)).Consistent
      (GaugeTheory.density b e W))
    (hD : ∀ x : Fin (h + 1) → L,
      traceDifference M₀ M₁ x + traceDifference M₀ M₁ (x ∘ Fin.rev) = 0) :
    Consistent (cotangent (h + r) (0 + s) (GaugeTheory.parity α β)) (cotangent h 0 (parity β₀ β₁))
      (GaugeTheory.density b e W) (matterDensity m₀ m₁ _ (fun a => (.inl (.inl a), 0)) b) :=
  holomorphicMatter m₀ m₁ (gaugeField_gauge b e hW hb) hh hc hb
    (treeCoupled_gauge b e hW hb ghosts_base) hD

variable {A : LinearMap.BilinForm ℂ L} (hs : 2 ≤ s) (hA : A.Nondegenerate) (hA' : A.IsSymm)
  (hi : ∀ x y z, A ⁅x, y⁆ z = A x ⁅y, z⁆)

include hs hA' hi

/-- **Theories of Chern–Simons type with chiral matter on a surface defect.** Let there be at least
two topological directions normal to the defect `ℂ`. The matter in `M₀` and `M₁` defines a theory
with a defect if and only if the trace forms of `M₀` and `M₁` are equal. -/
theorem chernSimons_chiralMatter (ho : Odd (1 + r + (0 + s))) :
    Consistent (ChernSimons.free ho hA b) (cotangent 1 0 (parity β₀ β₁))
      (ChernSimons.density (1 + r) A b) (matterDensity m₀ m₁ _ (fun a => (a, 0)) b) ↔
        LieModule.traceForm ℂ L M₀ = LieModule.traceForm ℂ L M₁ :=
  chiralMatter_iff m₀ m₁ (gaugeField_chernSimons ho hA hA' hi b) (by omega)
    (chernSimons (by omega) ho hA hA' hi b) (.inl hs)

/-- **Theories of Chern–Simons type with matter on a holomorphic defect** of any dimension `h ≥ 1`.
Let there be at least two topological directions normal to the defect. The matter in `M₀` and `M₁`
defines a theory with a defect if `Tr_(M₀)(x_0 ⋯ x_h) - Tr_(M₁)(x_0 ⋯ x_h)` changes its sign when
the order of the `x_k` is reversed. -/
theorem chernSimons_holomorphicMatter (hh : 0 < h) (ho : Odd (h + r + (0 + s)))
    (hD : ∀ x : Fin (h + 1) → L,
      traceDifference M₀ M₁ x + traceDifference M₀ M₁ (x ∘ Fin.rev) = 0) :
    Consistent (ChernSimons.free ho hA b) (cotangent h 0 (parity β₀ β₁))
      (ChernSimons.density (h + r) A b) (matterDensity m₀ m₁ _ (fun a => (a, 0)) b) :=
  holomorphicMatter m₀ m₁ (gaugeField_chernSimons ho hA hA' hi b) hh (by omega)
    (chernSimons (by omega) ho hA hA' hi b) (.inl hs) hD

end Bulk

section Charges

variable {ι α κ : Type} {r s : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype α]
  [Fintype ι] [Fintype κ] [DecidableEq κ] {G : PairingData ι (1 + r) (0 + s)}
  {F : Alg G.odd (1 + r)}

/-- **Charged chiral fields.** Let the bulk be as in `chiralMatter_iff`. Let the fields `Y^j` on the
defect have the parities `o j` and the weights `w j`, linear forms on `L`. The density
`(-1)^(r+s) ∑ b_j w_j(c) Y^j` defines a theory with a defect if and only if the `w j` vanish on the
brackets of `L` and `∑ (-1)^(o j) w_j(x) w_j(y) = 0` for all `x` and `y`. -/
theorem chiralWeights_iff {b : Module.Basis α ℂ L} {g : α → Jet ι r} (hg : GaugeField G F b g)
    (hc : 0 < r + s) (hb : G.Consistent F) (hm : TreeCoupled G F (Set.range fun a => (g a).1))
    (o : κ → Bool) (w : κ → L →ₗ[ℂ] ℂ) : Consistent G (cotangent 1 0 o) F
      (density G o g (fun a => Matrix.diagonal fun j => w j (b a)) 0) ↔
        (∀ j, ∀ x y : L, w j ⁅x, y⁆ = 0) ∧
          ∀ x y, ∑ j, (-1) ^ (o j).toNat * (w j x * w j y) = 0 := by
  let ρ : L →ₗ[ℂ] Matrix κ κ ℂ := (Matrix.diagonalLinearMap κ ℂ ℂ) ∘ₗ LinearMap.pi w
  have h1 (x : L) : ρ x = Matrix.diagonal fun j => w j x := rfl
  have hρ (x : L) (i j : κ) (h : ρ x i j ≠ 0) : o i = o j := by
    by_contra h0
    exact h (Matrix.diagonal_apply_ne _ fun h1 => h0 (congrArg o h1))
  refine (chiralDefect_iff (ρ := ρ) hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩) hρ
    (zero_mem _) Homogeneous.zero hc hb hm).trans ?_
  rw [map_zero, map_zero, and_iff_right rfl]
  refine and_congr ⟨fun h j x y => ?_, fun h x y => ?_⟩ ⟨fun h x y => ?_, fun h => ?_⟩
  · have h2 := congrFun (congrFun (h x y) j) j
    rw [h1, h1, h1, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h2
    rw [h2]
    ring
  · rw [h1, h1, h1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [h, mul_comm (w _ x), sub_self]
    exact Matrix.diagonal_zero
  · have h2 := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    rw [superForm_apply, h1, h1, Matrix.diagonal_mul_diagonal, superTrace_apply] at h2
    simpa only [Matrix.diagonal_apply_eq, LinearMap.zero_apply] using h2
  · refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [superForm_apply, h1, h1, Matrix.diagonal_mul_diagonal, superTrace_apply]
    simpa only [Matrix.diagonal_apply_eq, LinearMap.zero_apply] using h x y

/-- **An abelian gauge field.** Let the bulk be as in `chiralMatter_iff`, with `L` one-dimensional.
Chiral fields of charges `q_j` and parities `o j` define a theory with a defect if and only if
`∑ (-1)^(o j) q_j² = 0`. -/
theorem chiralCharges_iff {b : Module.Basis Unit ℂ L} {g : Unit → Jet ι r}
    (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F (Set.range fun a => (g a).1)) (o : κ → Bool) (q : κ → ℂ) :
    Consistent G (cotangent 1 0 o) F (density G o g (fun _ => Matrix.diagonal q) 0) ↔
      ∑ j, (-1) ^ (o j).toNat * q j ^ 2 = 0 := by
  have h1 (x : L) : x = b.repr x () • b () := by
    conv_lhs => rw [← b.sum_repr x, Fintype.sum_unique]
  have h := chiralWeights_iff hg hc hb hm o fun j => q j • b.coord ()
  have h2 (j : κ) (a : Unit) : (q j • b.coord ()) (b a) = q j := by simp
  simp only [h2] at h
  refine h.trans ⟨fun h' => ?_, fun h' => ⟨fun j x y => ?_, fun x y => ?_⟩⟩
  · simpa only [h2, ← pow_two] using h'.2 (b ()) (b ())
  · rw [h1 x, h1 y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, map_zero]
  · have h3 : ∑ j, (-1) ^ (o j).toNat * ((q j • b.coord ()) x * (q j • b.coord ()) y) =
        b.repr x () * b.repr y () * ∑ j, (-1) ^ (o j).toNat * q j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      ring
    rw [h3, h', mul_zero]

/-- **One charged field.** Let the bulk be as in `chiralMatter_iff`, with `L` one-dimensional. One
chiral field of charge `q ≠ 0`, for example one `βγ` system of charge one, does not define a theory
with a defect. -/
theorem chiralCharge_single {b : Module.Basis Unit ℂ L} {g : Unit → Jet ι r}
    (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F (Set.range fun a => (g a).1)) (o : Unit → Bool) {q : Unit → ℂ}
    (hq : q () ≠ 0) :
    ¬Consistent G (cotangent 1 0 o) F (density G o g (fun _ => Matrix.diagonal q) 0) := by
  refine (chiralCharges_iff hg hc hb hm o q).not.mpr ?_
  rw [Fintype.sum_unique]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq)

end Charges

section GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α n : Type} {r s : ℕ} [Fintype α] [Fintype ι] [Fintype n]
  {G : PairingData ι (1 + r) (0 + s)} {F : Alg G.odd (1 + r)}

/-- The action of `gl_n` on `N₀ + N₁` copies of the fundamental representation. -/
def ChiralDefect.flavors (n : Type) (N₀ N₁ : ℕ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × (Fin N₀ ⊕ Fin N₁)) (n × (Fin N₀ ⊕ Fin N₁)) ℂ where
  toFun x := Matrix.blockDiagonal fun _ => x
  map_add' _ _ := Matrix.blockDiagonal_add _ _
  map_smul' c _ := Matrix.blockDiagonal_smul c _

theorem ChiralDefect.flavors_apply (n : Type) (N₀ N₁ : ℕ) (x : Matrix n n ℂ) :
    flavors n N₀ N₁ x = Matrix.blockDiagonal fun _ : Fin N₀ ⊕ Fin N₁ => x := rfl

/-- The parities of the fields with values in these copies: even for the first `N₀`. -/
abbrev ChiralDefect.flavorParity (n : Type) (N₀ N₁ : ℕ) (j : n × (Fin N₀ ⊕ Fin N₁)) : Bool :=
  j.2.isRight

/-- The form `Str(x y)` on the copies is `(N₀ - N₁) tr(x y)`. -/
theorem ChiralDefect.superForm_flavors (N₀ N₁ : ℕ) (x y : Matrix n n ℂ) :
    superForm (flavorParity n N₀ N₁) (flavors n N₀ N₁) x y =
      ((N₀ : ℂ) - N₁) * (x * y).trace := by
  rw [superForm_apply, flavors_apply, flavors_apply, ← Matrix.blockDiagonal_mul, superTrace_apply,
    Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply_eq, Fintype.sum_sum_type, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [flavorParity]
  ring

/-- **Chiral fields in the fundamental representation of `gl_n`.** Let the bulk be as in
`chiralMatter_iff`, with `L = gl_n` and `n ≥ 1`. On the defect let there be `N₀` copies of even
fields and `N₁` copies of odd fields in the fundamental representation. They define a theory with a
defect if and only if `N₀ = N₁`. -/
theorem chiralFlavors_iff [Nonempty n] {b : Module.Basis α ℂ (Matrix n n ℂ)} {g : α → Jet ι r}
    (hg : GaugeField G F b g) (hc : 0 < r + s) (hb : G.Consistent F)
    (hm : TreeCoupled G F (Set.range fun a => (g a).1)) (N₀ N₁ : ℕ) :
    Consistent G (cotangent 1 0 (flavorParity n N₀ N₁)) F
      (density G _ g (fun a => flavors n N₀ N₁ (b a)) 0) ↔ N₀ = N₁ := by
  have hρ (x : Matrix n n ℂ) (i j : n × (Fin N₀ ⊕ Fin N₁)) (h : flavors n N₀ N₁ x i j ≠ 0) :
      flavorParity n N₀ N₁ i = flavorParity n N₀ N₁ j := by
    by_contra h0
    refine h ((congrFun (congrFun (flavors_apply n N₀ N₁ x) i) j).trans ?_)
    exact Matrix.blockDiagonal_apply_ne (fun _ => x) i.1 j.1 fun h1 => h0 (congrArg Sum.isRight h1)
  have hr (x y : Matrix n n ℂ) : flavors n N₀ N₁ ⁅x, y⁆ = flavors n N₀ N₁ x * flavors n N₀ N₁ y -
      flavors n N₀ N₁ y * flavors n N₀ N₁ x := by
    simp only [flavors_apply]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_sub]
    rfl
  rw [chiralDefect_iff hg (B := Set.range fun a => (g a).1) (fun a => ⟨a, rfl⟩) hρ (zero_mem _)
    Homogeneous.zero hc hb hm, map_zero, map_zero, and_iff_right hr, and_iff_right rfl]
  constructor
  · intro h
    have h2 := (superForm_flavors N₀ N₁ 1 1).symm.trans
      (LinearMap.congr_fun (LinearMap.congr_fun h 1) 1)
    rw [mul_one, Matrix.trace_one] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact_mod_cast sub_eq_zero.mp h3
  · rintro rfl
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [superForm_flavors, sub_self, zero_mul]
    rfl

variable [DecidableEq n] [Nonempty n] {k l : ℂ}

/-- **Four-dimensional Chern–Simons theory of `gl_n` with chiral fields** on the holomorphic plane
at a point of the topological plane, `(H,T) = (1,2)`. With `N₀` copies of even fields and `N₁`
copies of odd fields in the fundamental representation it is a theory if and only if `N₀ = N₁`. -/
theorem chernSimons_chiralFlavors (hk : k ≠ 0) (hl : k + Fintype.card n * l ≠ 0)
    (b : Module.Basis α ℂ (Matrix n n ℂ)) (N₀ N₁ : ℕ) :
    Consistent (r := 0) (t := 0) (s := 2) (ChernSimons.free (H := 1 + 0) (T := 0 + 2) (by decide)
      (ChernSimons.matrixForm_nondegenerate hk hl) b) (cotangent 1 0 (flavorParity n N₀ N₁))
        (ChernSimons.density (1 + 0) (ChernSimons.matrixForm k l) b)
          (density _ _ (fun a => (a, 0)) (fun a => flavors n N₀ N₁ (b a)) 0) ↔ N₀ = N₁ :=
  chiralFlavors_iff (gaugeField_chernSimons _ _ ChernSimons.matrixForm_symm
    ChernSimons.matrixForm_invariant b) (by decide) (chernSimons_gl le_rfl (by decide) hk hl b)
      (.inl le_rfl) N₀ N₁

/-- One `βγ` system in the fundamental representation of `gl_n`, for `n = 1` of charge one, on the
holomorphic plane in four-dimensional Chern–Simons theory does not define a theory. -/
theorem chernSimons_chiral_single (hk : k ≠ 0) (hl : k + Fintype.card n * l ≠ 0)
    (b : Module.Basis α ℂ (Matrix n n ℂ)) :
    ¬Consistent (r := 0) (t := 0) (s := 2) (ChernSimons.free (H := 1 + 0) (T := 0 + 2) (by decide)
      (ChernSimons.matrixForm_nondegenerate hk hl) b) (cotangent 1 0 (flavorParity n 1 0))
        (ChernSimons.density (1 + 0) (ChernSimons.matrixForm k l) b)
          (density _ _ (fun a => (a, 0)) (fun a => flavors n 1 0 (b a)) 0) :=
  (chernSimons_chiralFlavors hk hl b 1 0).not.mpr one_ne_zero

end GeneralLinear

end HTProof.Pairing.Examples
end

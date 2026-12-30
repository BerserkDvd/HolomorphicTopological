module

public import HTProof.Examples.GaugeInterface
public import HTProof.Examples.Quivers.Levels
public import HTProof.Examples.Quivers.Theories
public import HTProof.Uniform.Walls

/-!
# Interfaces at which the level jumps, for all sizes at once

Layer D, an example for D13 and M6 of `SPEC.md`, section 8. The bulk is `ℂ × ℝ`, with the gauge theory of a quiver and
any superpotential, and the interface is the surface `ℂ` where the real coordinate `u` vanishes. On the two sides there
are level terms

  `½ (∑_γ [c_γ ∂c_γ] ⊗ k γ + ∑_(γ, γ') [c_γ] [∂c_γ'] ⊗ l γ γ')`

with coefficients `K₀` for `u < 0` and `K₁` for `u > 0` (`Level`). The coefficients are any small even ones with
`l γ γ' = l γ' γ`. They can depend on `ħ²` and on the `ν_c`, that is on the numbers of the indices. Their values are the
Chern–Simons terms `½ K(c, ∂c)` for `K(y, z) = ∑_γ k γ tr(y_γ z_γ) + ħ ∑_(γ, γ') l γ γ' tr y_γ tr z_γ'`
(`value_levelTerms`). On the interface there are even and odd chiral fields as in `Surface.lean`.

* `levelCoupling_zero`: in the bulk every level gives a theory for all sizes.
* `interface_eta`: the vector field on the coupling of the interface is the difference of the two level terms plus the
  anomaly of the chiral fields times `x²`.
* `interface_iff`: the three vector fields are zero if and only if the jump of the level is the anomaly,

    `k₁ γ - k₀ γ = ∑_c n(γ, c) ν_c x²` and `l₁ γ γ' - l₀ γ γ' = -n(γ, γ') x²`

  (`Jumps`). Here `n(c, d)` is the number of the arrows between `c` and `d` in both directions, where a loop counts
  twice, those of the even fields minus those of the odd fields. The matter fields of the bulk do not contribute.
* `interface_theory_iff`: this is also the condition that the values define an interface between two theories for all
  finite sets of indices and all even `ħ`.
* `jumps_quarks`: for one gauge node, with fields on the interface in the adjoint and in the fundamental representation.
  For `N × N` matrices and `N_f` flavours a chiral fermion in the adjoint representation changes the level by
  `-ħ x² (2 N tr(y z) - 2 tr y tr z)`, and one in the fundamental representation by `-ħ x² N_f tr(y z)`.

For matrices of a given size this is `gaugeInterface_iff` in `GaugeInterface.lean`, where the sign and the normalization
of the level are explained and sources are cited.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open Pairing.Examples.GaugeTheory (polynomial density chernSimons chernSimons_base chernSimons_even charge_chernSimons)
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

/-! ## The level terms of the bulk -/

section Words

variable {Γ F μ : Type} [Fintype Γ] {V : Type} [AddCommGroup V] [Module ℂ V]

variable (μ) in
/-- **The level terms of the bulk** `ℂ × ℝ` with any coefficients:
`½ (∑_γ [c_γ ∂c_γ] ⊗ k γ + ∑_(γ, γ') [c_γ] [∂c_γ'] ⊗ l γ γ')`. -/
def levelTerms (k : Γ → V) (l : Γ → Γ → V) : Classes (free Γ μ (1 + 0) (0 + 1)).odd (1 + 0) ⊗[ℂ] V :=
  (2 : ℂ)⁻¹ • (∑ γ, wordsClass Γ μ (0 + 1) [[ghostLetter γ 0, ghostLetter γ (Pi.single 0 1)]] ⊗ₜ[ℂ] k γ +
    ∑ γ, ∑ γ', wordsClass Γ μ (0 + 1) [[ghostLetter γ 0], [ghostLetter γ' (Pi.single 0 1)]] ⊗ₜ[ℂ] l γ γ')

variable (Γ F) in
/-- **A level** of a quiver gauge theory on `ℂ × ℝ` for all sizes: coefficients `k γ` of `½ [c_γ ∂c_γ]` and
`l γ γ' = l γ' γ` of `½ [c_γ] [∂c_γ']`, which are even and small. They can depend on the parameters, on `ħ²` and on the
variables `ν_c`. -/
structure Level {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) where
  k : Γ → Coeff (Γ ⊕ F) R
  l : Γ → Γ → Coeff (Γ ⊕ F) R
  k_mem : ∀ γ, k γ ∈ Coeff.ideal _ P
  l_mem : ∀ γ γ', l γ γ' ∈ Coeff.ideal _ P
  k_even : ∀ γ, Coeff.parity _ P (k γ) = k γ
  l_even : ∀ γ γ', Coeff.parity _ P (l γ γ') = l γ γ'
  l_comm : ∀ γ γ', l γ γ' = l γ' γ

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} (a : Types μ (Γ ⊕ F))

/-- The level terms are uniform interactions without momenta. -/
theorem levelTerms_few (K : Level Γ F P) : levelTerms μ K.k K.l ∈
    fewCouplings (free Γ μ (1 + 0) (0 + 1)).odd (types a) (1 + 0) P (fun _ => False) IsMomentum 0
      (1 + 0 + (0 + 1)) := by
  have h0 (γ : Γ) (u : Fin (1 + 0) → ℕ) :
    Point.par (letterOdd (free Γ μ (1 + 0) (0 + 1)).odd (1 + 0)) (ghostLetter γ u) = 1 := rfl
  refine Submodule.smul_mem _ _ (add_mem (Submodule.sum_mem _ fun γ _ => ?_) (Submodule.sum_mem _ fun γ _ =>
    Submodule.sum_mem _ fun γ' _ => ?_))
  · refine Uniform.words_few (List.cons_ne_nil _ _) (fun w hw => ?_) ?_ ?_ (K.k_mem γ) (K.k_even γ)
    · rw [List.mem_singleton.mp hw]
      exact ⟨List.cons_ne_nil _ _, .inl γ, rfl, rfl, rfl⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil, h0]
      norm_num
    · simp [IsMomentum]
  · refine Uniform.words_few (List.cons_ne_nil _ _) (List.forall_mem_cons.mpr ⟨?_, fun w hw => ?_⟩) ?_ ?_
      (K.l_mem γ γ') (K.l_even γ γ')
    · exact ⟨List.cons_ne_nil _ _, .inl γ, rfl, rfl⟩
    · rw [List.mem_singleton.mp hw]
      exact ⟨List.cons_ne_nil _ _, .inl γ', rfl, rfl⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deg_cons, deg_nil, h0]
      norm_num
    · simp [IsMomentum]

variable [Fintype μ] {W : Classes (free Γ μ (1 + 0) (0 + 1)).odd (1 + 0) ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
  (hW : W ∈ potentials a (1 + 0) (0 + 1)) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- **The coupling of the bulk with a level.** -/
def levelCoupling (K : Level Γ F P) : Space (types a) (free Γ μ (1 + 0) (0 + 1)) P (1 + 0 + (0 + 1)) :=
  ⟨(coupling a P (by omega) hW hx he).val + levelTerms μ K.k K.l,
    add_mem (Subtype.property _) (fewCouplings_le (levelTerms_few a K))⟩

/-- The coupling of the bulk with a level has at most one momentum in each term. -/
theorem levelCoupling_few (K : Level Γ F P) : (levelCoupling a hW hx he K).val ∈
    fewCouplings (free Γ μ (1 + 0) (0 + 1)).odd (types a) (1 + 0) P (fun _ => False) IsMomentum 1
      (1 + 0 + (0 + 1)) :=
  add_mem (coupling_few a (by omega) hW hx he) (fewCouplings_mono (Nat.zero_le 1) (levelTerms_few a K))

end Words

/-! ## The bulk with a level is a theory -/

section Bulk

variable {Γ F μ : Type} [Fintype Γ] (a : Types μ (Γ ⊕ F)) {R : Type} [Ring R] [Algebra ℂ R] {I : Type} [Fintype I]
  {τ : I → Γ ⊕ F}

variable (τ) in
/-- The matrix of the ghosts at a gauge node in the bulk, with a derivative of the order `u`. -/
abbrev bulkMatrix (u : Fin (1 + 0) → ℕ) (γ : Γ) : Matrix (Indices τ (.inl γ)) (Indices τ (.inl γ))
    (Alg (Entries (Indices τ) a (1 + 0) (0 + 1)).odd (1 + 0)) := ghostMatrix a u (.inl γ)

/-- The Chern–Simons term for the form of a level. -/
theorem chernSimons_levelForm (k : Γ → ℂ) (l : Γ → Γ → ℂ) :
    chernSimons (H := 1 + 0) (T := 0 + 1) (β := Components (Indices τ) a) (gaugeBasis (Indices τ)) (levelForm k l) 0 =
      (2 : ℂ)⁻¹ • (∑ γ, k γ • (bulkMatrix a τ 0 γ * bulkMatrix a τ (Pi.single 0 1) γ).trace +
        ∑ γ, ∑ γ', l γ γ' • ((bulkMatrix a τ 0 γ).trace * (bulkMatrix a τ (Pi.single 0 1) γ').trace)) := by
  let z (u : Fin (1 + 0) → ℕ) (p : Ghosts (Indices τ)) :=
    jet (Entries (Indices τ) a (1 + 0) (0 + 1)).odd (.inl (.inl p)) u
  refine congrArg _ (Eq.trans ?_ (sum_levelForm k l (z 0) (z (Pi.single 0 1))))
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg (_ • ·) (congrArg (_ * ·) ?_)
  rw [Pairing.Examples.GaugeTheory.ghost, Operator.step]
  exact congrArg (jet _ _) (zero_add _)

variable (τ) in
/-- The forms of the single level terms. -/
def unitForm : Γ ⊕ Γ × Γ → LinearMap.BilinForm ℂ (Gauge (Indices τ)) :=
  Sum.elim (fun γ => levelForm (Pi.single γ 1) 0) fun y => levelForm 0 (Pi.single y.1 (Pi.single y.2 1))

/-- **The value of the level terms** is a sum of Chern–Simons terms. -/
theorem value_levelTerms (Q : Parameters R) (k : Γ → Coeff (Γ ⊕ F) R) (l : Γ → Γ → Coeff (Γ ⊕ F) R) :
    value (Entries (Indices τ) a (1 + 0) (0 + 1)) (names a (1 + 0) (0 + 1) τ) Q (levelTerms μ k l) =
      ∑ j, (Entries (Indices τ) a (1 + 0) (0 + 1)).localClass (chernSimons (gaugeBasis (Indices τ)) (unitForm τ j) 0)
        ⊗ₜ[ℂ] Sum.elim (fun γ => Coeff.value Q (sizes τ) (k γ))
          (fun y => Q.hbar * Coeff.value Q (sizes τ) (l y.1 y.2)) j := by
  let E := Entries (Indices τ) a (1 + 0) (0 + 1)
  have h1 (γ : Γ) : E.localClass (chernSimons (gaugeBasis (Indices τ)) (unitForm τ (.inl γ)) 0) = (2 : ℂ)⁻¹ •
      E.localClass (bulkMatrix a τ 0 γ * bulkMatrix a τ (Pi.single 0 1) γ).trace := by
    refine (congrArg E.localClass (chernSimons_levelForm a _ _)).trans ?_
    rw [Finset.sum_eq_single γ (fun δ _ hδ => by rw [Pi.single_eq_of_ne hδ, zero_smul])
      fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_smul]
  have h2 (γ γ' : Γ) : E.localClass (chernSimons (gaugeBasis (Indices τ)) (unitForm τ (.inr (γ, γ'))) 0) = (2 : ℂ)⁻¹ •
      E.localClass ((bulkMatrix a τ 0 γ).trace * (bulkMatrix a τ (Pi.single 0 1) γ').trace) := by
    refine (congrArg E.localClass (chernSimons_levelForm a _ _)).trans ?_
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single γ (fun δ _ hδ => ?_) fun h => absurd (Finset.mem_univ _) h,
      Finset.sum_eq_single γ' (fun δ _ hδ => ?_) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same,
        Pi.single_eq_same, one_smul, map_smul]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hδ, zero_smul]
    · simp only [Pi.single_eq_of_ne hδ, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, levelTerms, map_smul, map_add, map_sum, map_sum, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun γ _ => ?_) (Finset.sum_congr rfl fun γ _ => ?_)
  · rw [h1, ← smul_tmul', value_words, List.length_singleton, Nat.sub_self, pow_zero, one_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [trace_two (τ := τ) _ _ _ (a := .inl γ) (b := .inl γ) rfl rfl, block_ghost rfl, block_ghost rfl]
    rfl
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [h2, ← smul_tmul', value_words]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
    rw [trace_one (τ := τ) _ _ (a := .inl γ) rfl, trace_one (τ := τ) _ _ (a := .inl γ') rfl, block_ghost rfl,
      block_ghost rfl, show 0 + 1 + 1 - 1 = 1 from rfl, pow_one]
    rfl

variable [Fintype μ] {P : Parameters R}
  {W : Classes (free Γ μ (1 + 0) (0 + 1)).odd (1 + 0) ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
  (hW : W ∈ potentials a (1 + 0) (0 + 1)) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- **Every level defines a theory in the bulk** `ℂ × ℝ` for all sizes: the vector field is zero at the coupling of a
quiver with any superpotential and any level. -/
theorem levelCoupling_zero (K : Level Γ F P) : eta (Defect.dim_pos one_pos) (free_compatible (1 + 0) (0 + 1))
    (types_opposite a (1 + 0) (0 + 1)) (levelCoupling a hW hx he K) = 0 := by
  refine Subtype.ext (eq_zero_of_values (P := P) (free := fun _ => False) (d := 1 + 0 + (0 + 1) + 1)
    (Subtype.property _) fun I _ τ => ⟨_, 0 + 1, Entries (Indices τ) a (1 + 0) (0 + 1), names a (1 + 0) (0 + 1) τ,
      fun ħ _ => ?_⟩)
  obtain ⟨f, hf, hg⟩ := (levelCoupling a hW hx he K).exists_family
  rw [eta_eq _ _ _ _ hf hg P.nil]
  obtain ⟨w, hc, hp, hv⟩ := value_coupling (τ := τ) a (by omega) hW hx he ħ
  let b := gaugeBasis (Indices τ)
  let e := fieldBasis (Indices τ) a
  let Q := P.atNumber ħ
  let D := Pairing.Examples.GaugeTheory.data b e
    (Pairing.Examples.GaugeTheory.polynomial_base (H := 1 + 0) (T := 0 + 1) (α := Ghosts (Indices τ)) w) hp
  let E := Entries (Indices τ) a (1 + 0) (0 + 1)
  obtain ⟨_, _, _, h0⟩ := D.consistent le_rfl (Pairing.Examples.GaugeTheory.charge_variation b e)
    ((congrArg E.localClass hc).trans (map_zero _))
  let y : Γ ⊕ Γ × Γ → R := Sum.elim (fun γ => Coeff.value Q (sizes τ) (K.k γ))
    (fun y => Q.hbar * Coeff.value Q (sizes τ) (K.l y.1 y.2))
  have hy : ∀ j, y j ∈ Q.ideal := Sum.forall.mpr ⟨fun γ => Coeff.value_mem Q _ (K.k_mem γ), fun y =>
    Q.ideal.mul_mem_left _ (Coeff.value_mem Q _ (K.l_mem y.1 y.2))⟩
  have hy' : ∀ j, Q.parity (y j) = y j := Sum.forall.mpr ⟨fun γ => by
    change Q.parity (Coeff.value Q _ (K.k γ)) = Coeff.value Q _ (K.k γ)
    rw [Coeff.value_parity, show Coeff.parity _ Q (K.k γ) = K.k γ from K.k_even γ], fun y => by
    change Q.parity (Q.hbar * Coeff.value Q _ (K.l y.1 y.2)) = Q.hbar * Coeff.value Q _ (K.l y.1 y.2)
    rw [map_mul, Q.even, Coeff.value_parity, show Coeff.parity _ Q (K.l y.1 y.2) = K.l y.1 y.2 from
      K.l_even y.1 y.2]⟩
  have hO (j) := chernSimons_base (H := 1 + 0) (T := 0 + 1) (β := Components (Indices τ) a) b (unitForm τ j) 0
  have hO' (j) := chernSimons_even (H := 1 + 0) (T := 0 + 1) (β := Components (Indices τ) a) b (unitForm τ j) 0
  let g := D.interaction (Nat.add_pos_left one_pos _) Q hx he + ∑ j, E.coupling Q (hO' j) (hy j) (hy' j)
  have hg' : g.val = value E (names a (1 + 0) (0 + 1) τ) Q (levelCoupling a hW hx he K).val := by
    change _ + ((∑ j, E.coupling Q (hO' j) (hy j) (hy' j) : E.SpaceAt Q (1 + 0 + (0 + 1))) : In E.odd (1 + 0) ⊗[ℂ] R) =
      value E _ Q ((coupling a P _ hW hx he).val + levelTerms μ K.k K.l)
    rw [map_add, value_levelTerms a Q, Submodule.coe_sum]
    refine congrArg (· + _) (Eq.trans ?_ hv.symm)
    exact congrArg (fun z => E.localClass z ⊗ₜ[ℂ] x) (Pairing.Examples.GaugeTheory.density_data b e _ hp)
  refine (TraceFamily.Good.eta_value (P := Q) (by omega) (types_opposite a (1 + 0) (0 + 1)) hf
    (cotangent_compatible _ _ _) (names a (1 + 0) (0 + 1) τ) (names_respects a (1 + 0) (0 + 1) τ)
      (loopSign (1 + 0 + (0 + 1))) P.nil g (by rw [hg]; exact hg')).trans ?_
  refine (D.eta_add_family hO hO' (Nat.add_pos_left one_pos _) (Q.withLoop (loopSign (1 + 0 + (0 + 1)))) hx he hy
    hy').trans ?_
  have h1 (j) : E.localClass (D.charge (chernSimons b (unitForm τ j) 0)) = 0 := by
    refine (congrArg E.localClass (charge_chernSimons (K := unitForm τ j) e ?_ 0)).trans
      (PairingData.localClass_derivative _ 0 _)
    rcases j with γ | y <;> exact levelForm_invariant _ _
  refine (congrArg₂ (· + ·) (congrArg Subtype.val (h0 R (Q.withLoop _) x hx he)) ((congrArg (_ • ·)
    (Finset.sum_eq_zero fun j _ => ?_)).trans (smul_zero _))).trans (add_zero _)
  exact (congrArg (· ⊗ₜ[ℂ] _) (h1 j)).trans (zero_tmul _ _)

end Bulk

/-! ## The restriction to the interface -/

section Restriction

variable {Γ F μ μ₀ μ₁ : Type} [Fintype Γ] {R : Type} [Ring R] [Algebra ℂ R]

/-- **The restriction of the level terms** to the interface. -/
theorem restrict_levelTerms (k : Γ → Coeff (Γ ⊕ F) R) {l : Γ → Γ → Coeff (Γ ⊕ F) R} (hl : ∀ γ γ', l γ γ' = l γ' γ) :
    (restrictInteraction (h := 1) (t := 0) (free Γ μ (1 + 0) (0 + 1)) (chiral μ₀ μ₁)).rTensor _ (levelTerms μ k l) =
      -surfaceLevels F μ μ₀ μ₁ 0 1 k l := by
  let o := letterOdd (theory (free Γ μ (1 + 0) (0 + 1)).odd (chiral μ₀ μ₁) 0).odd 1
  let f (γ : Γ) (u : Fin 1 → ℕ) := surfaceGhost (μ := μ) (μ₀ := μ₀) (μ₁ := μ₁) (r := 0) γ u
  let u := Pi.single (M := fun _ : Fin 1 => ℕ) 0 1
  have h0 (γ : Γ) (v : Fin 1 → ℕ) : Point.par o (f γ v) = 1 := rfl
  have h1 (γ : Γ) : restrictInteraction (h := 1) (t := 0) (free Γ μ (1 + 0) (0 + 1)) (chiral μ₀ μ₁)
      (wordsClass Γ μ (0 + 1) [[ghostLetter γ 0, ghostLetter γ (Pi.single 0 1)]]) =
        -surfaceSingle Γ F μ μ₀ μ₁ 0 1 (.inl γ) := by
    refine (mapInteraction_words _ _ _).trans ?_
    change wordClass _ 1 (wordProduct o [[f γ 0, f γ u]]) = -wordClass _ 1 (wordProduct o [[f γ u, f γ 0]])
    have h2 := (word_cyclic o).append [f γ 0] [f γ u]
    simp only [List.singleton_append, deg_cons, deg_nil, h0, add_zero, mul_one, pow_one, neg_smul, one_smul] at h2
    rw [wordProduct_cons, wordProduct_cons, h2, neg_mul, map_neg]
  have h2 (γ γ' : Γ) : restrictInteraction (h := 1) (t := 0) (free Γ μ (1 + 0) (0 + 1)) (chiral μ₀ μ₁)
      (wordsClass Γ μ (0 + 1) [[ghostLetter γ 0], [ghostLetter γ' (Pi.single 0 1)]]) =
        -surfaceDouble Γ F μ μ₀ μ₁ 0 1 (.inl γ') (.inl γ) := by
    refine (mapInteraction_words _ _ _).trans ?_
    change wordClass _ 1 (wordProduct o [[f γ 0], [f γ' u]]) = -wordClass _ 1 (wordProduct o [[f γ' u], [f γ 0]])
    have h2 := word_comm o [f γ 0] [f γ' u]
    simp only [deg_cons, deg_nil, h0, add_zero, mul_one, pow_one, neg_smul, one_smul] at h2
    rw [wordProduct_cons, wordProduct_cons, wordProduct_cons, wordProduct_cons, wordProduct_nil, mul_one, mul_one, h2,
      map_neg]
  rw [levelTerms, surfaceLevels, map_smul, map_add, map_sum, map_sum]
  refine (congrArg _ ((congrArg₂ (· + ·) ?_ ?_).trans (neg_add _ _).symm)).trans (smul_neg _ _)
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun γ _ => by rw [LinearMap.rTensor_tmul, h1, neg_tmul]
  · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun γ' _ => by rw [LinearMap.rTensor_tmul, h2, neg_tmul, hl]

end Restriction

/-! ## The interface -/

section Interface

variable {Γ F μ μ₀ μ₁ : Type} [Fintype Γ] [Fintype F] [Fintype μ] [Fintype μ₀] [Fintype μ₁] (a : Types μ (Γ ⊕ F))
  (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F)) {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  {W : Classes (free Γ μ (1 + 0) (0 + 1)).odd (1 + 0) ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
  (hW : W ∈ potentials a (1 + 0) (0 + 1)) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) (K₀ K₁ : Level Γ F P)

omit [Fintype Γ] [Fintype F] [Fintype μ] in
/-- Two fields which are not momenta are not paired. -/
theorem unpaired (i j : (Γ ⊕ μ) ⊕ (Γ ⊕ μ)) (hi : ¬IsMomentum i) (hj : ¬IsMomentum j) :
    (free Γ μ (1 + 0) (0 + 1)).pair i j = 0 := by
  rcases i with i | i
  · rcases j with j | j
    · rfl
    · exact absurd rfl hj
  · exact absurd rfl hi

/-- **D13 for all sizes at once: the vector field of an interface at which the level jumps.** It is the difference of
the two level terms on the interface plus the anomaly of the chiral fields. -/
theorem interface_eta : (wallEta one_pos chiral_compatible (types_opposite a _ _) (chiralTypes_opposite a₀ a₁)
    (levelCoupling a hW hx he K₀) (levelCoupling a hW hx he K₁) (chiralCoupling a a₀ a₁ P hx he)).val =
      surfaceLevels F μ μ₀ μ₁ 0 1 (K₁.k - K₀.k) (K₁.l - K₀.l) + withParameter (x ^ 2) (surfaceAnomaly μ a₀ a₁ 0 1) := by
  have h1 : (levelCoupling a hW hx he K₁).val - (levelCoupling a hW hx he K₀).val =
      levelTerms μ K₁.k K₁.l - levelTerms μ K₀.k K₀.l := add_sub_add_left_eq_sub _ _ _
  have h2 : (levelCoupling a hW hx he K₀).val - (coupling a P (by omega) hW hx he).val = levelTerms μ K₀.k K₀.l :=
    add_sub_cancel_left _ _
  have h3 := defectEta_common (g := levelCoupling a hW hx he K₀) one_pos chiral_compatible (types_opposite a _ _)
    (chiralTypes_opposite a₀ a₁) (free_compatible (1 + 0) (0 + 1)) (K := IsMomentum) unpaired
      (g₀ := coupling a P (by omega) hW hx he) (δ := chiralCoupling a a₀ a₁ P hx he)
        (coupling_few a (by omega) hW hx he) (chiralTerms_few a a₀ a₁ hx he) (by rw [h2]; exact levelTerms_few a K₀)
  refine congrArg₂ (· + ·) ?_ ((congrArg Subtype.val h3).trans
    (surface_eta a a₀ a₁ (r := 0) (s := 1) one_pos (.inl le_rfl) hW hx he))
  rw [h1, map_sub, restrict_levelTerms _ K₁.l_comm, restrict_levelTerms _ K₀.l_comm, surfaceLevels_sub]
  norm_num
  abel

/-- **The condition on the levels**: the jump of the level is the anomaly of the chiral fields. Let `n(c, d)` be the
number of the even minus the odd chiral fields between two nodes (`chiralNumber`). The condition is

  `k₁ γ - k₀ γ = ∑_c n(γ, c) ν_c x²` and `l₁ γ γ' - l₀ γ γ' = -n(γ, γ') x²`. -/
def Jumps (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F)) (x : R) (K₀ K₁ : Level Γ F P) : Prop :=
  (∀ γ, K₁.k γ - K₀.k γ = ∑ c, chiralNumber a₀ a₁ (.inl γ) c •
    (MvPolynomial.X (some c) : MvPolynomial (Option (Γ ⊕ F)) ℂ) ⊗ₜ[ℂ] (x ^ 2)) ∧
  ∀ γ γ', K₁.l γ γ' - K₀.l γ γ' = -(chiralNumber a₀ a₁ (.inl γ) (.inl γ') •
    (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ) ⊗ₜ[ℂ] (x ^ 2))

/-- **The jump of the level is the anomaly, for all sizes at once.** The couplings of the two sides and of the interface
are zeros of the three vector fields if and only if the levels satisfy the condition `Jumps`. -/
theorem interface_iff : (eta (Defect.dim_pos one_pos) (free_compatible (1 + 0) (0 + 1)) (types_opposite a _ _)
      (levelCoupling a hW hx he K₀) = 0 ∧ eta (Defect.dim_pos one_pos) (free_compatible (1 + 0) (0 + 1))
        (types_opposite a _ _) (levelCoupling a hW hx he K₁) = 0 ∧
    wallEta one_pos chiral_compatible (types_opposite a _ _) (chiralTypes_opposite a₀ a₁)
      (levelCoupling a hW hx he K₀) (levelCoupling a hW hx he K₁) (chiralCoupling a a₀ a₁ P hx he) = 0) ↔
        Jumps a₀ a₁ x K₀ K₁ := by
  rw [and_iff_right (levelCoupling_zero a hW hx he K₀), and_iff_right (levelCoupling_zero a hW hx he K₁),
    Subtype.ext_iff, interface_eta, surfaceAnomaly_levels, ← surfaceLevels_add]
  refine (surfaceLevels_zero_iff a a₀ a₁ fun γ γ' => ?_).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [K₁.l_comm, K₀.l_comm, chiralNumber_comm]
  · rw [funext_iff, funext_iff]
    refine and_congr (forall_congr' fun γ => ?_) (forall_congr' fun γ => funext_iff.trans (forall_congr' fun γ' => ?_))
    · exact add_neg_eq_zero (a := K₁.k γ - K₀.k γ)
    · exact add_eq_zero_iff_eq_neg (a := K₁.l γ γ' - K₀.l γ γ')

/-- **D13 for all sizes at once.** The values of the couplings define an interface between two theories for all finite
sets of indices and all even `ħ` if and only if the levels satisfy the condition `Jumps`. -/
theorem interface_theory_iff : (∀ (I : Type) [Fintype I] (τ : I → Γ ⊕ F) (ħ : R) (hħ : P.parity ħ = ħ),
    Wall.IsTheory ((levelCoupling a hW hx he K₀).ev τ ħ hħ) ((levelCoupling a hW hx he K₁).ev τ ħ hħ)
      ((chiralCoupling a a₀ a₁ P hx he).ev τ ħ hħ)) ↔ Jumps a₀ a₁ x K₀ K₁ := by
  rw [← interface_iff a a₀ a₁ hW hx he K₀ K₁]
  refine (wallSolution_iff one_pos chiral_compatible (types_opposite a _ _) (chiralTypes_opposite a₀ a₁)
    (free_compatible (1 + 0) (0 + 1)) (K := IsMomentum) unpaired (levelCoupling_few a hW hx he K₀) ?_
      (chiralTerms_few a a₀ a₁ hx he)).symm
  have h1 : (levelCoupling a hW hx he K₁).val - (levelCoupling a hW hx he K₀).val =
      levelTerms μ K₁.k K₁.l - levelTerms μ K₀.k K₀.l := add_sub_add_left_eq_sub _ _ _
  rw [h1]
  exact sub_mem (levelTerms_few a K₁) (levelTerms_few a K₀)

end Interface

/-! ## One gauge node -/

section Example

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- **The jump of the level for `𝔤𝔩_N`, for all `N` at once.** The quiver has one gauge node and one flavour node. On
the interface there are even fields in the adjoint representation for `μ₀` and in the fundamental representation for
`φ₀`, and odd ones for `μ₁` and `φ₁`. -/
theorem jumps_quarks (μ₀ φ₀ μ₁ φ₁ : Type) [Fintype μ₀] [Fintype φ₀] [Fintype μ₁] [Fintype φ₁] (x : R)
    (K₀ K₁ : Level Unit Unit P) : Jumps (adjointsAndQuarks μ₀ φ₀) (adjointsAndQuarks μ₁ φ₁) x K₀ K₁ ↔
      K₁.k () - K₀.k () = (2 * (Fintype.card μ₀ - Fintype.card μ₁) : ℤ) •
          (MvPolynomial.X (some (.inl ())) : MvPolynomial (Option (Unit ⊕ Unit)) ℂ) ⊗ₜ[ℂ] (x ^ 2) +
        (Fintype.card φ₀ - Fintype.card φ₁ : ℤ) •
          (MvPolynomial.X (some (.inr ())) : MvPolynomial (Option (Unit ⊕ Unit)) ℂ) ⊗ₜ[ℂ] (x ^ 2) ∧
      K₁.l () () - K₀.l () () = -((2 * (Fintype.card μ₀ - Fintype.card μ₁) : ℤ) •
        (1 : MvPolynomial (Option (Unit ⊕ Unit)) ℂ) ⊗ₜ[ℂ] (x ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := arrows_quarks μ₀ φ₀
  obtain ⟨h4, h5, h6⟩ := arrows_quarks μ₁ φ₁
  have h7 : chiralNumber (adjointsAndQuarks μ₀ φ₀) (adjointsAndQuarks μ₁ φ₁) (.inl ()) (.inl ()) =
      2 * (Fintype.card μ₀ - Fintype.card μ₁) := by
    rw [chiralNumber, h1, h4]
    ring
  have h8 : chiralNumber (adjointsAndQuarks μ₀ φ₀) (adjointsAndQuarks μ₁ φ₁) (.inl ()) (.inr ()) =
      Fintype.card φ₀ - Fintype.card φ₁ := by
    rw [chiralNumber, h2, h3, h5, h6]
    ring
  let f (c : Unit ⊕ Unit) : Coeff (Unit ⊕ Unit) R := chiralNumber (adjointsAndQuarks μ₀ φ₀) (adjointsAndQuarks μ₁ φ₁)
    (.inl ()) c • (MvPolynomial.X (some c) : MvPolynomial (Option (Unit ⊕ Unit)) ℂ) ⊗ₜ[ℂ] (x ^ 2)
  have h9 : ∑ c, f c = f (.inl ()) + f (.inr ()) := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  rw [← h7, ← h8]
  exact and_congr ⟨fun h => (h ()).trans h9, fun h _ => h.trans h9.symm⟩ ⟨fun h => h () (), fun h _ _ => h⟩

end Example

end HTProof.Uniform.Quiver
end

module

public import HTProof.Examples.Quivers.SurfaceTheory

/-!
# The anomaly of chiral matter as a level, and the criterion on a surface

Layer D, an example for M6 of `SPEC.md`, section 8, in the notation of `Surface.lean`. The level terms on the surface
are `½ (∑_γ [∂c_γ c_γ] ⊗ k γ + ∑_(γ, γ') [∂c_γ] [c_γ'] ⊗ l γ γ')` (`surfaceLevels`).

* `surfaceLevels_zero_iff`: they determine their coefficients `k γ` and `l γ γ' = l γ' γ`. For this two indices for each
  gauge node are enough (`levelForm_zero`).
* `surfaceAnomaly_levels`: the anomaly of the chiral fields is the level term with `k γ = -∑_c n(γ, c) ν_c x²` and
  `l γ γ' = n(γ, γ') x²`. Here `n(c, d)` is the number of the arrows between `c` and `d` in both directions, where a
  loop counts twice, those of the even fields minus those of the odd fields (`chiralNumber`).

Let the bulk be a theory (`Allowed`): there is a topological direction, or the arrows of the bulk are balanced.

* `surface_iff`: if `x² ≠ 0`, the vector field on the coupling of the surface is zero if and only if `n(γ, c) = 0` for
  all gauge nodes `γ` and all nodes `c`.
* `surface_solution`: then the values define a theory with a defect for all finite sets of indices, every even `ħ` and
  every superpotential.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic TensorProduct
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

/-! ## The bilinear forms of the levels -/

section Forms

variable {Γ F : Type} [Fintype Γ] {K : Γ ⊕ F → Type} [∀ c, Fintype (K c)] (k : Γ → ℂ) (l : Γ → Γ → ℂ)

/-- **The bilinear form of a level** with the coefficients `k γ` and `l γ γ'`:
`∑_γ k γ tr(y_γ z_γ) + ∑_(γ, γ') l γ γ' tr y_γ tr z_γ'`. -/
def levelForm : LinearMap.BilinForm ℂ (Gauge K) :=
  LinearMap.mk₂ ℂ (fun y z => ∑ γ, k γ * (y γ * z γ).trace + ∑ γ, ∑ γ', l γ γ' * ((y γ).trace * (z γ').trace))
    (fun x y z => by
      simp only [Pi.add_apply, Matrix.trace_add, mul_add, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c y z => by
      simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun γ _ => by ring) (Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun γ' _ => by ring))
    (fun x y z => by
      simp only [Pi.add_apply, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c y z => by
      simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun γ _ => by ring) (Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun γ' _ => by ring))

theorem levelForm_apply (y z : Gauge K) : levelForm k l y z =
    ∑ γ, k γ * (y γ * z γ).trace + ∑ γ, ∑ γ', l γ γ' * ((y γ).trace * (z γ').trace) := rfl

variable [∀ c, DecidableEq (K c)]

/-- The form of a level is invariant. -/
theorem levelForm_invariant (y z w : Gauge K) : levelForm k l ⁅y, z⁆ w = levelForm k l y ⁅z, w⁆ := by
  have h1 (γ : Γ) : (⁅y, z⁆ γ * w γ).trace = (y γ * ⁅z, w⁆ γ).trace := by
    change ((y γ * z γ - z γ * y γ) * w γ).trace = (y γ * (z γ * w γ - w γ * z γ)).trace
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (z γ), Matrix.mul_assoc]
  have h2 (y z : Gauge K) (γ : Γ) : (⁅y, z⁆ γ).trace = 0 := by
    change (y γ * z γ - z γ * y γ).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  simp only [levelForm_apply, h1, h2, zero_mul, mul_zero]

variable {k l} in
/-- The coefficients of a level are determined by its form, if there are two indices for each gauge node. -/
theorem levelForm_zero (hK : ∀ γ : Γ, Nontrivial (K (.inl γ))) (h : levelForm (K := K) k l = 0) : k = 0 ∧ l = 0 := by
  have h1 (γ : Γ) (M N : Matrix (K (.inl γ)) (K (.inl γ)) ℂ) (hM : M.trace = 0) :
      levelForm k l (Pi.single γ M) (Pi.single γ N) = k γ * (M * N).trace := by
    have h2 (δ : Γ) : (Pi.single (M := fun γ : Γ => Matrix (K (.inl γ)) (K (.inl γ)) ℂ) γ M δ).trace = 0 := by
      by_cases hδ : δ = γ
      · subst hδ
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hδ, Matrix.trace_zero]
    rw [levelForm_apply, Finset.sum_eq_single γ, Pi.single_eq_same, Pi.single_eq_same]
    · simp only [h2, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    · intro δ _ hδ
      rw [Pi.single_eq_of_ne hδ, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have hk : k = 0 := by
    funext γ
    obtain ⟨i, j, hij⟩ := hK γ
    have h2 := h1 γ (Matrix.single i j 1) (Matrix.single j i 1) (Matrix.trace_single_eq_of_ne _ _ _ hij)
    rw [h, Matrix.single_mul_single_same, Matrix.trace_single_eq_same, mul_one, mul_one] at h2
    exact h2.symm
  refine ⟨hk, funext fun γ => funext fun γ' => ?_⟩
  obtain ⟨i, -, -⟩ := hK γ
  obtain ⟨j, -, -⟩ := hK γ'
  have h2 : levelForm k l (Pi.single γ (Matrix.single i i 1)) (Pi.single γ' (Matrix.single j j 1)) = l γ γ' := by
    rw [levelForm_apply, hk]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single γ, Finset.sum_eq_single γ', Pi.single_eq_same, Pi.single_eq_same,
      Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, mul_one, mul_one]
    · intro δ _ hδ
      rw [Pi.single_eq_of_ne hδ, Matrix.trace_zero, mul_zero, mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
    · intro δ _ hδ
      refine Finset.sum_eq_zero fun δ' _ => ?_
      rw [Pi.single_eq_of_ne hδ, Matrix.trace_zero, zero_mul, mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rw [h] at h2
  exact h2.symm

variable {A : Type} [Ring A] [Algebra ℂ A]

/-- The sum over the labels of two ghosts for the form of a level. -/
theorem sum_levelForm (z₀ z₁ : Ghosts K → A) :
    ∑ p, ∑ q, levelForm k l (gaugeBasis K p) (gaugeBasis K q) • (z₀ p * z₁ q) =
      ∑ γ, k γ • (nodeMatrix z₀ (.inl γ) * nodeMatrix z₁ (.inl γ)).trace +
        ∑ γ, ∑ γ', l γ γ' • ((nodeMatrix z₀ (.inl γ)).trace * (nodeMatrix z₁ (.inl γ')).trace) := by
  have h1 (γ γ' : Γ) : (nodeMatrix z₀ (.inl γ)).trace * (nodeMatrix z₁ (.inl γ')).trace =
      ∑ p, ∑ q, ((gaugeBasis K p γ).trace * (gaugeBasis K q γ').trace) • (z₀ p * z₁ q) := by
    rw [← sum_trace, ← sum_trace, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => smul_mul_smul_comm _ _ _ _
  have h2 (γ : Γ) : (nodeMatrix z₀ (.inl γ) * nodeMatrix z₁ (.inl γ)).trace =
      ∑ p, ∑ q, (gaugeBasis K p γ * gaugeBasis K q γ).trace • (z₀ p * z₁ q) := (sum_trace_mul z₀ z₁ (.inl γ)).symm
  have h3 (f : Γ → ℂ) (T : Γ → Ghosts K → Ghosts K → ℂ) : ∑ γ, f γ • ∑ p, ∑ q, T γ p q • (z₀ p * z₁ q) =
      ∑ p, ∑ q, (∑ γ, f γ * T γ p q) • (z₀ p * z₁ q) := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_comm)
  simp only [h1, h2, h3]
  rw [Finset.sum_comm (s := Finset.univ (α := Γ)) (t := Finset.univ (α := Ghosts K)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Γ)) (t := Finset.univ (α := Ghosts K)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [levelForm_apply, add_smul, Finset.sum_smul (s := Finset.univ (α := Γ)) (f := fun γ => ∑ γ', _)]

end Forms

/-! ## The level terms in words -/

section Words

variable {Γ F μ μ₀ μ₁ : Type} [Fintype Γ] {r s : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable (F μ μ₀ μ₁ r s) in
/-- **The level terms on the surface** with any coefficients:
`½ (∑_γ [∂c_γ c_γ] ⊗ k γ + ∑_(γ, γ') [∂c_γ] [c_γ'] ⊗ l γ γ')`. -/
def surfaceLevels (k : Γ → V) (l : Γ → Γ → V) :
    Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 ⊗[ℂ] V :=
  (2 : ℂ)⁻¹ • (∑ γ, surfaceSingle Γ F μ μ₀ μ₁ r s (.inl γ) ⊗ₜ[ℂ] k γ +
    ∑ γ, ∑ γ', surfaceDouble Γ F μ μ₀ μ₁ r s (.inl γ) (.inl γ') ⊗ₜ[ℂ] l γ γ')

theorem surfaceLevels_add (k k' : Γ → V) (l l' : Γ → Γ → V) : surfaceLevels F μ μ₀ μ₁ r s (k + k') (l + l') =
    surfaceLevels F μ μ₀ μ₁ r s k l + surfaceLevels F μ μ₀ μ₁ r s k' l' := by
  simp only [surfaceLevels, Pi.add_apply, tmul_add, Finset.sum_add_distrib]
  module

theorem surfaceLevels_sub (k k' : Γ → V) (l l' : Γ → Γ → V) : surfaceLevels F μ μ₀ μ₁ r s (k - k') (l - l') =
    surfaceLevels F μ μ₀ μ₁ r s k l - surfaceLevels F μ μ₀ μ₁ r s k' l' := by
  simp only [surfaceLevels, Pi.sub_apply, tmul_sub, Finset.sum_sub_distrib]
  module

variable (a : Types μ (Γ ⊕ F)) (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F))

/-- Two indices for each gauge node. -/
def twice (p : Γ × Fin 2) : Γ ⊕ F := .inl p.1

include a a₀ a₁

/-- The sum over the labels of two ghosts `[∂c^p c^q]` with symmetric coefficients `f p q` determines the coefficients.
-/
theorem levelSum_zero {R I : Type} [Ring R] [Algebra ℂ R] [Fintype I] {τ : I → Γ ⊕ F}
    {f : Ghosts (Indices τ) → Ghosts (Indices τ) → ℂ} (hf : ∀ p q, f p q = f q p) {y : R} (hy : y ≠ 0)
    (h : levelSum a a₀ a₁ (r := r) (s := s) f ⊗ₜ[ℂ] y = 0) (p q : Ghosts (Indices τ)) : f p q = 0 := by
  have h1 (p q : Ghosts (Indices τ)) : Pairing.Examples.ChiralSurface.levelClass (Components (Indices τ) a) r s
      (Pairing.Examples.ChiralDefect.parity (Components (Indices τ) a₀) (Components (Indices τ) a₁)) p q =
        (Surface a a₀ a₁ r s τ).localClass (surfaceJet a a₀ a₁ (Pi.single 0 1) p * surfaceJet a a₀ a₁ 0 q) := by
    refine congrArg (fun y => (Surface a a₀ a₁ r s τ).localClass (y * _)) ?_
    rw [Pairing.Examples.ChiralDefect.ghost, Operator.step, zero_add]
  refine (smul_eq_zero.mp (Pairing.Examples.ChiralSurface.levelClass_zero (β := Components (Indices τ) a) (r := r)
    (s := s) (C := fun p q => f p q • y) (fun p q => by rw [hf]) (Eq.trans ?_ h) p q)).resolve_right hy
  simp only [levelSum, sum_tmul, tmul_smul, h1, ← smul_tmul']

/-- The level terms with numbers as coefficients determine the numbers. -/
theorem levels_zero {k : Γ → ℂ} {l : Γ → Γ → ℂ} (hl : ∀ γ γ', l γ γ' = l γ' γ)
    (h : ∑ γ, k γ • surfaceSingle Γ F μ μ₀ μ₁ r s (.inl γ) +
      ∑ γ, ∑ γ', l γ γ' • surfaceDouble Γ F μ μ₀ μ₁ r s (.inl γ) (.inl γ') = 0) : k = 0 ∧ l = 0 := by
  let τ : Γ × Fin 2 → Γ ⊕ F := twice
  let Q : Parameters ℂ := .commutative ⊥ 1 (pow_one _) 1
  let Φ : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 →ₗ[ℂ] _ :=
    (value (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q ∘ₗ withParameter 1) ∘ₗ
      (TensorProduct.mk ℂ _ (MvPolynomial (Option (Γ ⊕ F)) ℂ)).flip 1
  have h1 (γ : Γ) : Φ (surfaceSingle Γ F μ μ₀ μ₁ r s (.inl γ)) = (Surface a a₀ a₁ r s τ).localClass
      (surfaceMatrix a a₀ a₁ r s τ (Pi.single 0 1) (.inl γ) * surfaceMatrix a a₀ a₁ r s τ 0 (.inl γ)).trace
        ⊗ₜ[ℂ] (1 : ℂ) := by
    refine (value_word (Surface a a₀ a₁ r s τ) (surfaceNames a a₀ a₁ r s τ) Q _ 1).trans ?_
    rw [trace_two (τ := τ) _ _ _ (a := .inl γ) (b := .inl γ) rfl rfl, block_surfaceGhost a a₀ a₁ rfl,
      block_surfaceGhost a a₀ a₁ rfl]
  have h2 (γ γ' : Γ) : Φ (surfaceDouble Γ F μ μ₀ μ₁ r s (.inl γ) (.inl γ')) = (Surface a a₀ a₁ r s τ).localClass
      ((surfaceMatrix a a₀ a₁ r s τ (Pi.single 0 1) (.inl γ)).trace *
        (surfaceMatrix a a₀ a₁ r s τ 0 (.inl γ')).trace) ⊗ₜ[ℂ] (1 : ℂ) := by
    refine (value_surfaceDouble a a₀ a₁ Q 1 (.inl γ) (.inl γ')).trans (congrArg _ ?_)
    exact mul_one _
  have h3 := congrArg Φ h
  simp only [map_add, map_sum, map_smul, map_zero, h1, h2] at h3
  have h4 : levelSum a a₀ a₁ (r := r) (s := s) (fun p q => levelForm k l (gaugeBasis (Indices τ) p)
      (gaugeBasis (Indices τ) q)) ⊗ₜ[ℂ] (1 : ℂ) = 0 := by
    refine Eq.trans ?_ h3
    have h5 := congrArg (fun y => (Surface a a₀ a₁ r s τ).localClass y ⊗ₜ[ℂ] (1 : ℂ))
      (sum_levelForm k l (surfaceJet a a₀ a₁ (r := r) (s := s) (τ := τ) (Pi.single 0 1)) (surfaceJet a a₀ a₁ 0))
    simp only [map_add, map_sum, map_smul, add_tmul, sum_tmul, ← smul_tmul'] at h5
    simp only [levelSum, sum_tmul, ← smul_tmul']
    exact h5
  have hs (y z : Gauge (Indices τ)) : levelForm k l y z = levelForm k l z y := by
    rw [levelForm_apply, levelForm_apply, Finset.sum_comm (s := Finset.univ (α := Γ)) (t := Finset.univ (α := Γ))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun γ _ => by rw [Matrix.trace_mul_comm])
      (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => by rw [hl, mul_comm (Matrix.trace _)])
  refine levelForm_zero (K := Indices τ) (fun γ => ⟨⟨(γ, 0), rfl⟩, ⟨(γ, 1), rfl⟩, fun h' => ?_⟩)
    ((gaugeBasis (Indices τ)).ext fun p => (gaugeBasis (Indices τ)).ext fun q =>
      levelSum_zero a a₀ a₁ (fun p q => hs _ _) one_ne_zero h4 p q)
  exact zero_ne_one (congrArg (fun x => x.1.2) h')

/-- **The level terms determine their coefficients** `k γ` and `l γ γ'`, if the second ones are symmetric. -/
theorem surfaceLevels_zero_iff {k : Γ → V} {l : Γ → Γ → V} (hl : ∀ γ γ', l γ γ' = l γ' γ) :
    surfaceLevels F μ μ₀ μ₁ r s k l = 0 ↔ k = 0 ∧ l = 0 := by
  constructor
  · intro h
    have h1 := (smul_eq_zero.mp h).resolve_left (by norm_num)
    have h2 (f : Module.Dual ℂ V) : (fun γ => f (k γ)) = 0 ∧ (fun γ γ' => f (l γ γ')) = 0 := by
      refine levels_zero (F := F) (r := r) (s := s) a a₀ a₁ (fun γ γ' => by rw [hl]) ?_
      have h3 := congrArg (fun y => TensorProduct.rid ℂ _ (LinearMap.lTensor _ f y)) h1
      simpa only [map_add, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] using h3
    exact ⟨funext fun γ => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f => congrFun (h2 f).1 γ,
      funext fun γ => funext fun γ' => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f =>
        congrFun (congrFun (h2 f).2 γ) γ'⟩
  · rintro ⟨rfl, rfl⟩
    simp [surfaceLevels]

end Words

/-! ## The anomaly as a level -/

section Anomaly

variable {Γ F μ μ₀ μ₁ : Type} {r s : ℕ} (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F))

/-- **The number of the chiral fields between two nodes**: the arrows between `c` and `d` in both directions, those of
the even fields minus those of the odd fields. A loop counts twice. -/
def chiralNumber (c d : Γ ⊕ F) : ℤ := arrows a₀ c d + arrows a₀ d c - (arrows a₁ c d + arrows a₁ d c)

theorem chiralNumber_comm (c d : Γ ⊕ F) : chiralNumber a₀ a₁ c d = chiralNumber a₀ a₁ d c := by
  rw [chiralNumber, chiralNumber]
  ring

variable (Γ F μ μ₀ μ₁ r s) in
/-- One half of the interaction of an arrow, `[∂c_c c_c] ⊗ ν_d - [∂c_c] [c_d]`. -/
def halfLevel (c d : Γ ⊕ F) : Classes (theory (free Γ μ (1 + r) (0 + s)).odd (chiral μ₀ μ₁) r).odd 1 ⊗[ℂ]
    MvPolynomial (Option (Γ ⊕ F)) ℂ :=
  surfaceSingle Γ F μ μ₀ μ₁ r s c ⊗ₜ[ℂ] MvPolynomial.X (some d) - surfaceDouble Γ F μ μ₀ μ₁ r s c d ⊗ₜ[ℂ] 1

variable [Fintype Γ] [Fintype F]

/-- The interactions of the arrows, sorted by the nodes. -/
theorem sum_arrows_level {μ' : Type} [Fintype μ'] (a' : Types μ' (Γ ⊕ F)) :
    ∑ j, arrowLevel Γ F μ μ₀ μ₁ r s (a'.src j) (a'.tgt j) =
      ∑ c, ∑ d, (arrows a' c d + arrows a' d c : ℤ) • halfLevel Γ F μ μ₀ μ₁ r s c d := by
  rw [sum_arrows (a := a') (arrowLevel Γ F μ μ₀ μ₁ r s)]
  have h1 (c d : Γ ⊕ F) : arrowLevel Γ F μ μ₀ μ₁ r s c d =
      halfLevel Γ F μ μ₀ μ₁ r s c d + halfLevel Γ F μ μ₀ μ₁ r s d c := by
    rw [arrowLevel, halfLevel, halfLevel]
    abel
  simp only [h1, smul_add, add_smul, Finset.sum_add_distrib]
  exact congrArg _ Finset.sum_comm

variable [Fintype μ₀] [Fintype μ₁] {R : Type} [Ring R] [Algebra ℂ R]

/-- **The anomaly of the chiral fields is a level term**, with `k γ = -∑_c n(γ, c) ν_c` and `l γ γ' = n(γ, γ')` for the
numbers `n` of the chiral fields between two nodes. -/
theorem surfaceAnomaly_levels (y : R) : withParameter y (surfaceAnomaly μ a₀ a₁ r s) = surfaceLevels F μ μ₀ μ₁ r s
    (fun γ => -∑ c, chiralNumber a₀ a₁ (.inl γ) c • (MvPolynomial.X (some c) : MvPolynomial (Option (Γ ⊕ F)) ℂ) ⊗ₜ[ℂ] y)
      (fun γ γ' => chiralNumber a₀ a₁ (.inl γ) (.inl γ') • (1 : MvPolynomial (Option (Γ ⊕ F)) ℂ) ⊗ₜ[ℂ] y) := by
  have h1 (f : F) (d : Γ ⊕ F) : halfLevel Γ F μ μ₀ μ₁ r s (.inr f) d = 0 := by
    rw [halfLevel, surfaceSingle, surfaceDouble, Sum.elim_inr, Sum.elim_inr, zero_tmul, zero_tmul, sub_zero]
  have h2 (γ : Γ) (d : Γ ⊕ F) : withParameter y (halfLevel Γ F μ μ₀ μ₁ r s (.inl γ) d) =
      surfaceSingle Γ F μ μ₀ μ₁ r s (.inl γ) ⊗ₜ[ℂ] (MvPolynomial.X (some d) ⊗ₜ[ℂ] y) -
        surfaceDouble Γ F μ μ₀ μ₁ r s (.inl γ) d ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] y) := by
    rw [halfLevel, map_sub, withParameter_tmul, withParameter_tmul]
  have h3 (γ : Γ) (f : F) : surfaceDouble Γ F μ μ₀ μ₁ r s (.inl γ) (.inr f) = 0 := rfl
  have h4 : surfaceAnomaly μ a₀ a₁ r s = (2 : ℂ)⁻¹ • ∑ γ, ∑ d, -(chiralNumber a₀ a₁ (.inl γ) d •
      halfLevel Γ F μ μ₀ μ₁ r s (.inl γ) d) := by
    rw [surfaceAnomaly, sum_arrows_level, sum_arrows_level, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [h1, smul_zero, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [chiralNumber, ← sub_smul, ← neg_smul, neg_sub]
  rw [h4, map_smul, surfaceLevels, ← Finset.sum_add_distrib, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
  rw [map_sum, tmul_neg, tmul_sum]
  simp only [map_neg, map_zsmul, h2, smul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  rw [Fintype.sum_sum_type (f := fun d => chiralNumber a₀ a₁ (.inl γ) d • surfaceDouble Γ F μ μ₀ μ₁ r s (.inl γ) d ⊗ₜ[ℂ]
    ((1 : MvPolynomial (Option (Γ ⊕ F)) ℂ) ⊗ₜ[ℂ] y))]
  simp only [h3, zero_tmul, smul_zero, Finset.sum_const_zero, add_zero, tmul_smul]
  abel

variable (a : Types μ (Γ ⊕ F))

include a in
/-- The anomaly is zero if and only if the numbers of the even and of the odd chiral fields between a gauge node and any
node are the same. -/
theorem surfaceAnomaly_zero_iff {y : R} (hy : y ≠ 0) : withParameter y (surfaceAnomaly μ a₀ a₁ r s) = 0 ↔
    ∀ (γ : Γ) (c : Γ ⊕ F), chiralNumber a₀ a₁ (.inl γ) c = 0 := by
  rw [surfaceAnomaly_levels, surfaceLevels_zero_iff a a₀ a₁ fun γ γ' => by rw [chiralNumber_comm]]
  constructor
  · rintro ⟨h, -⟩ γ c
    have h1 : (∑ d, chiralNumber a₀ a₁ (.inl γ) d • (MvPolynomial.X (some d) : MvPolynomial (Option (Γ ⊕ F)) ℂ))
        ⊗ₜ[ℂ] y = 0 := by
      rw [sum_tmul]
      exact neg_eq_zero.mp (congrFun h γ)
    have h2 := congrArg (MvPolynomial.aeval (Pi.single (some c) (1 : ℂ))) (PairingData.zero_of_tmul hy h1)
    rw [map_sum, map_zero, Finset.sum_eq_single c] at h2
    · rw [map_zsmul, MvPolynomial.aeval_X, Pi.single_eq_same, zsmul_one] at h2
      exact_mod_cast h2
    · intro d _ hd
      rw [map_zsmul, MvPolynomial.aeval_X, Pi.single_eq_of_ne fun h' => hd (Option.some_injective _ h'), smul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · intro h
    simp only [h, zero_smul, Finset.sum_const_zero, neg_zero]
    exact ⟨rfl, rfl⟩

end Anomaly

/-! ## Theories with chiral matter on a surface -/

section Theory

variable {Γ F μ μ₀ μ₁ : Type} [Fintype Γ] [Fintype F] [Fintype μ] [Fintype μ₀] [Fintype μ₁] (a : Types μ (Γ ⊕ F))
  (a₀ : Types μ₀ (Γ ⊕ F)) (a₁ : Types μ₁ (Γ ⊕ F)) {r s : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  (hc : 0 < r + s) (hb : Allowed a r s)
  {W : Classes (free Γ μ (1 + r) (0 + s)).odd (1 + r) ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
  (hW : W ∈ potentials a (1 + r) (0 + s)) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x)

include hc hb in
/-- The coupling of the bulk is a zero of the vector field. -/
theorem allowed_zero : eta (Defect.dim_pos hc) (free_compatible (1 + r) (0 + s)) (types_opposite a (1 + r) (0 + s))
    (coupling a P (by omega) hW hx he) = 0 := by
  rcases hb with h | ⟨h, h'⟩
  · exact quiver_topological a hx he h hW
  · obtain rfl : s = 0 := by omega
    exact quiver_zero (Nat.add_pos_left one_pos r) hW hx he h'

include hb in
/-- **The criterion for chiral matter on a surface**, if the bulk is a theory (`Allowed`) and `x² ≠ 0`: the numbers of
the even and of the odd chiral fields between a gauge node and any node are the same. Arrows in both directions are
counted. -/
theorem surface_iff (h0 : x ^ 2 ≠ 0) : defectEta one_pos hc chiral_compatible (types_opposite a _ _)
    (chiralTypes_opposite a₀ a₁) (coupling a P (by omega) hW hx he) (chiralCoupling a a₀ a₁ P hx he) = 0 ↔
      ∀ (γ : Γ) (c : Γ ⊕ F), chiralNumber a₀ a₁ (.inl γ) c = 0 := by
  rw [Subtype.ext_iff, surface_eta a a₀ a₁ hc hb hW hx he]
  exact surfaceAnomaly_zero_iff a₀ a₁ a h0

include hb in
/-- **Chiral matter on a surface for all sizes.** If the bulk is a theory (`Allowed`), and if the numbers of the even
and of the odd chiral fields between a gauge node and any node are the same, the values define a theory with a defect
for all finite sets of indices, every even `ħ` and every superpotential. -/
theorem surface_solution (h : ∀ (γ : Γ) (c : Γ ⊕ F), chiralNumber a₀ a₁ (.inl γ) c = 0) (I : Type) [Fintype I]
    (τ : I → Γ ⊕ F) (ħ : R) (hħ : P.parity ħ = ħ) :
    Defect.Solution ((free Γ μ (1 + r) (0 + s)).matrices (types a) τ) ((chiral μ₀ μ₁).matrices (chiralTypes a₀ a₁) τ)
      one_pos hc (matrices_compatible (types a) τ (free_compatible _ _)) (P.atLoop ħ hħ)
        ((coupling a P (by omega) hW hx he).ev τ ħ hħ) ((chiralCoupling a a₀ a₁ P hx he).ev τ ħ hħ) := by
  refine (defectSolution_iff one_pos hc chiral_compatible (types_opposite a _ _) (chiralTypes_opposite a₀ a₁)
    (free_compatible _ _) _ _).mp ⟨allowed_zero a hc hb hW hx he, ?_⟩ I τ ħ hħ
  rw [Subtype.ext_iff, surface_eta a a₀ a₁ hc hb hW hx he, surfaceAnomaly_levels]
  simp only [h, zero_smul, Finset.sum_const_zero, neg_zero]
  exact (surfaceLevels_zero_iff a a₀ a₁ fun _ _ => rfl).mpr ⟨rfl, rfl⟩

end Theory

end HTProof.Uniform.Quiver
end

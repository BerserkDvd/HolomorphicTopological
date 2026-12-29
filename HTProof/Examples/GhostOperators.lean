module

public import HTProof.Examples.ChernSimons
public import HTProof.Examples.Coefficients
public import HTProof.Examples.CubicLevel
public import HTProof.Examples.DefectPoint
public import HTProof.Fields.OneLoop

/-!
# Operators made from the ghosts, on a defect without fields of its own

Layer D, statements D8 and D9 of `SPEC.md`. The bulk is `ℂ^(h+r) × ℝ^(t+s)` with a density `F` which
defines a theory, and the defect `ℂ^h × ℝ^t`, for example a point, has no fields of its own. It is
assumed that only graphs with a single edge join the bulk to the defect in the vector field:
`s ≥ 2`, or the condition `Charged` on the letters.

* **One pair of couplings.** For given even parameters `x`, `y` with `x y ≠ 0` the couplings `F ⊗ x`
  in the bulk and `E ⊗ y` on the defect define a theory if and only if `{F, E}` is a total
  derivative along the defect, up to a constant (`isTheory_iff_class`), and at a point if and only
  if `{F, E} = 0` (`isTheory_point`).
* **Ghosts** (`Ghosts`) of a Lie algebra `L` with a basis `b_a` in a bulk theory are odd fields
  `c^a` with the variations `{F, c^a} = ½ [c, c]^a`. Examples are the ghosts of the gauge theories
  of BF type (`gauge_ghosts` in `LocalOperator.lean`) and the fields of the theories of Chern–Simons
  type (`chernSimons_ghosts` in `ChernSimonsGhosts.lean`).
* **The criteria.** On a defect of odd dimension `λ(c)` defines a theory if and only if the linear
  form `λ` vanishes on `[L, L]` (`Ghosts.linear_iff`), and `B(c, [c, c])` always does for an
  invariant form `B` (`Ghosts.threeForm`). On a defect of even dimension `½ ω(c, c)` defines a
  theory if and only if `ω` is a cocycle (`Ghosts.twoForm_iff`), and `K(∂_z c, ∂_w c)` always does
  for an invariant form `K` (`Ghosts.bilinear`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Operator.PairingData Defect Defect.Oriented GaugeTheory Coefficients MvPolynomial
open TensorProduct
open scoped Classical

namespace LocalOperator

section Coupling

variable {ι : Type} [Fintype ι] {h t r s : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
  {x y : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hy : y ∈ P.ideal) (hy' : P.parity y = y)

/-- **The condition on one pair of couplings.** Let `F` define a theory in the bulk, and let `s ≥
2`, or let the condition `Charged` on the letters hold, so that only graphs with a single edge join
the bulk to the defect in the vector field. For given even parameters `x`, `y` with `x y ≠ 0` the
couplings `F ⊗ x` in the bulk and `E ⊗ y` on the defect define a theory if and only if the charge of
`F` applied to `E` is a total derivative along the defect, up to a constant. -/
theorem isTheory_iff_class {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)}
    {E : Alg (labels G.odd h t r).odd h} (hc : 0 < r+s) (hB : G.Consistent F)
    (hE : Homogeneous (labels G.odd h t r).odd (h+t) E) (hm : 2 ≤ s ∨ ∃ b, Charged G F E b)
    (hxy : x * y ≠ 0) : IsTheory (P := P) (G.coupling P hB.homogeneous hx hx')
      ((labels G.odd h t r).coupling P hE hy hy') ↔
        (labels G.odd h t r).localClass (bulkCharge G hc hB.homogeneous E) = 0 := by
  have h1 := defectEta_tree G P hB.compatible hc hB.homogeneous hE hm hx hx' hy hy'
  have h2 : Intrinsic.bulkEta hB.compatible (dim_pos hc) (G.coupling P hB.homogeneous hx hx') = 0 :=
    (consistent_iff_bulkEta (dim_pos hc) hB.compatible hB.homogeneous).mp hB R P x hx hx'
  refine ((isTheory_iff hB.compatible hc).trans (and_iff_right h2)).trans
    ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at h1
    have h3 := (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by norm_num))
    exact PairingData.zero_of_tmul hxy h3
  · rw [h0, zero_tmul, smul_zero] at h1
    exact Subtype.ext h1

/-- **Local operators to first order.** Let `F` define a theory in the bulk, and let `O` be an even
operator of the bulk at a point, or an even density on a defect `ℝ^t` with `t` even. Let `s ≥ 2`, or
let the condition `Charged` on the letters hold, so that only graphs with a single edge join the
bulk to the defect in the vector field. For given even parameters `x`, `y` with `x y ≠ 0` the
couplings `F ⊗ x` and `O ⊗ y` define a theory if and only if `{F, O} = 0`. Here `y² = 0` is allowed.
-/
theorem isTheory_point {G : PairingData ι (0+r) (t+s)} {F O : Alg G.odd (0+r)} (ht : Even t)
    (hc : 0 < r+s) (hB : G.Consistent F) (hO : Homogeneous G.odd (0+t) O)
    (hm : 2 ≤ s ∨ ∃ b, Charged G F (restrictOp G O) b) (hxy : x * y ≠ 0) :
    IsTheory (P := P) (G.coupling P hB.homogeneous hx hx')
      ((labels G.odd 0 t r).coupling P (restrictOp_homogeneous G hO) hy hy') ↔
        G.evolution (G.fieldVariation F)
          (G.fieldVariation_parity (dim_pos hc) hB.homogeneous) O = 0 := by
  have h1 : Homogeneous (labels G.odd 0 t r).odd (0+t+1)
      (bulkCharge G hc hB.homogeneous (restrictOp G O)) :=
    derivation_homogeneous _ _ _ _ (restrictOp_homogeneous G hO)
  rw [isTheory_iff_class P hx hx' hy hy' hc hB (restrictOp_homogeneous G hO) hm hxy,
    localClass_odd _ (by rw [zero_add]; exact ht.add_one) h1, bulkCharge_restrict,
    map_eq_zero_iff _ (restrictOp_injective G)]

end Coupling

section Restriction

variable {ι : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}

theorem restrict_derivative (c : Fin h) (x : Alg G.odd (h+r)) :
    restrictOp G (t := t) ((derivatives G.odd (h+r)).D (Fin.castAdd r c) x) =
      (derivatives _ h).D c (restrictOp G x) := by
  have h0 : (Fin.append 0 0 : Fin (h+r) → ℕ) = 0 := append_parts 0
  have h1 := restrictOp_iterD G (t := t) (Pi.single c 1) 0 x
  rwa [← Intrinsic.single_castAdd, iterD_single, iterD_single, h0, iterD_zero] at h1

/-- A total derivative along the defect is a total derivative in the bulk. -/
theorem class_bulk {x : Alg G.odd (h+r)}
    (hx : (labels G.odd h t r).localClass (restrictOp G x) = 0) : G.localClass x = 0 := by
  let e := restrictEquiv G (t := t)
  have h1 := PairingData.localClass_detect (labels G.odd h t r)
    (G.localClass ∘ₗ e.symm.toLinearMap) (fun c y => ?_) ?_ hx
  · exact (congrArg G.localClass (e.symm_apply_apply x)).symm.trans h1
  · obtain ⟨y, rfl⟩ := e.surjective y
    refine (congrArg _ (restrict_derivative c y).symm).trans ?_
    exact (congrArg G.localClass (e.symm_apply_apply _)).trans (G.localClass_derivative _ _)
  · refine (congrArg G.localClass (map_one e.symm)).trans ?_
    simpa using G.localClass_scalar 1

end Restriction

section Ghosts

variable {ι α : Type} [Fintype ι] [Fintype α] {h t r s : ℕ} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L]

/-- The bulk fields `c^a` for some labels `c`, without derivatives. -/
abbrev letters (G : PairingData ι (h+r) (t+s)) (c : α → ι) (a : α) : Alg G.odd (h+r) :=
  jet G.odd (c a) 0

/-- **Ghosts** of a Lie algebra `L` with a basis `b_a` in a bulk theory with density `F`: odd fields
`c^a` with the variations `{F, c^a} = ½ [c, c]^a`. -/
structure Ghosts (G : PairingData ι (h+r) (t+s)) (F : Alg G.odd (h+r)) (b : Module.Basis α ℂ L)
    (c : α → ι) : Prop where
  injective : Function.Injective c
  odd : ∀ a, G.odd (c a) = true
  variation : ∀ a, G.fieldVariation F (c a) =
    (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (letters G c) (letters G c) a

namespace Ghosts

variable {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)} {b : Module.Basis α ℂ L}
  {c : α → ι} (hg : Ghosts G F b c)

include hg

theorem letter_odd (a : α) : Homogeneous G.odd 1 (letters G c a) := by
  have h1 := homogeneous_jet G.odd (c a) (0 : Fin (h+r) → ℕ)
  rwa [hg.odd] at h1

theorem square_even (a : α) :
    Homogeneous G.odd 2 (GaugeTheory.bracket b b (letters G c) (letters G c) a) :=
  bilin_homogeneous _ hg.letter_odd hg.letter_odd

theorem square_central (p q : α) :
    letters G c p * GaugeTheory.bracket b b (letters G c) (letters G c) q =
      (1 : ℂ) • (GaugeTheory.bracket b b (letters G c) (letters G c) q * letters G c p) :=
  even_central even_two (hg.square_even q) _

section Variation

variable (hc : 0 < r+s) (hF : Homogeneous G.odd (h+r+(t+s)) F)

theorem charge_letter (a : α) :
    G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF) (letters G c a) =
      (2 : ℂ)⁻¹ • GaugeTheory.bracket b b (letters G c) (letters G c) a := by
  rw [evolution_jet, iterD_zero, hg.variation]

theorem charge_bilin {γ : Type} [Fintype γ] (k : α → γ → ℂ) (y : γ → Alg G.odd (h+r)) :
    G.evolution (G.fieldVariation F)
      (G.fieldVariation_parity (dim_pos hc) hF) (bilin k (letters G c) y) =
      (2 : ℂ)⁻¹ • bilin k (GaugeTheory.bracket b b (letters G c) (letters G c)) y -
        bilin k (letters G c) fun q =>
          G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF) (y q) := by
  rw [derivation_bilin _ (twist G.odd 1) (evolution_mul G _ _) k (ε := -1) fun p => by
    simpa using twist_homogeneous 1 (hg.letter_odd p), neg_one_smul, ← sub_eq_add_neg]
  simp only [hg.charge_letter hc hF, bilin_smul_left]

/-- `{F, λ(c)} = ½ λ([c, c])` for a linear form `λ` on `L`. -/
theorem charge_linear (l : L →ₗ[ℂ] ℂ) :
    G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF)
      (∑ a, l (b a) • letters G c a) =
    (2 : ℂ)⁻¹ • bilin (fun p q => l ⁅b p, b q⁆) (letters G c) (letters G c) := by
  simp only [map_sum, map_smul, hg.charge_letter hc hF, bilin, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← sum_coord b l ⁅b p, b q⁆, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `{F, ½ ω(c, c)} = ½ ω([c, c], c)` for an antisymmetric form `ω` on `L`. -/
theorem charge_twoForm {ω : LinearMap.BilinForm ℂ L} (hω : ∀ x y, ω x y = -ω y x) :
    G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF)
      ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c)) =
    (2 : ℂ)⁻¹ • trilin (fun p q r => ω ⁅b p, b q⁆ (b r)) (letters G c) (letters G c)
      (letters G c) := by
  have h1 : (fun q p => ω (b p) (b q)) = fun q p => -ω (b q) (b p) := funext₂ fun _ _ => hω _ _
  have h2 : form b ω (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c)) =
      -form b ω (GaugeTheory.bracket b b (letters G c) (letters G c)) (letters G c) := by
    rw [form, bilin_swap _ hg.square_central, one_smul, h1]
    simp only [form, bilin, neg_smul, Finset.sum_neg_distrib]
  have h3 : form b ω (GaugeTheory.bracket b b (letters G c) (letters G c)) (letters G c) =
      trilin (fun p q r => ω ⁅b p, b q⁆ (b r)) (letters G c) (letters G c) (letters G c) := by
    refine (bilin_left _ _ _ _ _).trans (congrArg (trilin · _ _ _) ?_)
    funext p q r
    exact sum_coord b (LinearMap.flip ω (b r)) ⁅b p, b q⁆
  rw [map_smul, hg.charge_bilin hc hF]
  simp only [hg.charge_letter hc hF, bilin_smul_right]
  linear_combination (norm := module) (-4 : ℂ)⁻¹ • h2 + (2 : ℂ)⁻¹ • h3

/-- `{F, B(c, [c, c])} = 0` for an invariant form `B` on `L`. -/
theorem charge_threeForm {B : LinearMap.BilinForm ℂ L} (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF)
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c))) = 0 := by
  let g := GaugeTheory.bracket b b (letters G c) (letters G c)
  have h0 (a : α) : GaugeTheory.bracket b b (letters G c) g a = 0 :=
    bracket_cubic b (fun p q => anticommute (hg.letter_odd p) (hg.letter_odd q)) a hg.square_central
  have h0' (a : α) : GaugeTheory.bracket b b g (letters G c) a = 0 := by
    have h1 := bracket_swap b hg.square_central a
    rwa [h0, neg_one_smul, eq_comm, neg_eq_zero] at h1
  have h1 : form b B g g = 0 := by
    rw [form_bracket hi]
    simp only [form, bilin, h0, mul_zero, smul_zero, Finset.sum_const_zero]
  have h2 (a : α) : G.evolution (G.fieldVariation F)
    (G.fieldVariation_parity (dim_pos hc) hF) (g a) = 0 := by
    refine (hg.charge_bilin hc hF _ _).trans ?_
    simp only [hg.charge_letter hc hF, bilin_smul_right]
    exact (congrArg₂ (fun x y => (2 : ℂ)⁻¹ • x - (2 : ℂ)⁻¹ • y) (h0' a) (h0 a)).trans (by simp)
  have h3 : bilin (fun p q => B (b p) (b q)) (letters G c) (fun q =>
      G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF) (g q)) = 0 := by
    simp only [bilin, h2, mul_zero, smul_zero, Finset.sum_const_zero]
  exact (hg.charge_bilin hc hF _ _).trans
    ((congrArg₂ (fun x y => (2 : ℂ)⁻¹ • x - y) h1 h3).trans (by simp))

/-- `{F, ∂_z c} = [c, ∂_z c]`. -/
theorem charge_derivative (z : Fin (h+r)) (a : α) :
    G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF)
      ((derivatives G.odd (h+r)).D z (letters G c a)) =
        GaugeTheory.bracket b b (letters G c) (CubicLevel.del z (letters G c)) a := by
  rw [← iterD_single, evolution_iterD, hg.charge_letter hc hF, map_smul, iterD_single,
    CubicLevel.derivative_square z hg.letter_odd, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `{F, K(∂_z c, ∂_w c)} = 0` for an invariant form `K` on `L`. -/
theorem charge_bilinear (z w : Fin (h+r))
    {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆) :
    G.evolution (G.fieldVariation F) (G.fieldVariation_parity (dim_pos hc) hF)
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c))) = 0 := by
  have h1 (p : α) := (hg.letter_odd p).derivative z
  have h2 : GaugeTheory.bracket b b (CubicLevel.del z (letters G c)) (letters G c) =
      GaugeTheory.bracket b b (letters G c) (CubicLevel.del z (letters G c)) := funext fun a => by
    rw [bracket_swap b fun p q => anticommute (h1 p) (hg.letter_odd q), neg_neg, one_smul]
  refine (derivation_bilin _ (twist G.odd 1) (evolution_mul G _ _) _ (ε := -1) (fun p => by
    simpa using twist_homogeneous 1 (h1 p)) _).trans ?_
  simp only [hg.charge_derivative hc hF]
  rw [neg_one_smul, ← h2]
  exact add_neg_eq_zero.mpr (form_bracket hK _ _ _)

end Variation

end Ghosts

section Criteria

omit [Fintype ι] [Fintype α] in
/-- A linear condition on the vectors of `L` holds if it holds for the vectors of a basis. -/
theorem basis_induction (b : Module.Basis α ℂ L) {P : L → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (z : ℂ) x, P x → P (z • x))
    (basis : ∀ a, P (b a)) (x : L) : P x := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero (fun x y _ _ => add x y)
    (fun z x _ => smul z x) (b.mem_span x)
  rintro _ ⟨a, rfl⟩
  exact basis a

omit [Fintype ι] [Fintype α] in
/-- The cocycle condition holds if it holds for the vectors of a basis. -/
theorem cocycle_basis (b : Module.Basis α ℂ L) {ω : LinearMap.BilinForm ℂ L} (h : ∀ p q r,
    ω ⁅b p, b q⁆ (b r) + ω ⁅b q, b r⁆ (b p) + ω ⁅b r, b p⁆ (b q) = 0) (x y z : L) :
    ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := by
  induction x using basis_induction b with
  | zero => simp
  | add x x' hx hx' =>
    simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
    linear_combination hx + hx'
  | smul u x hx =>
    simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination u * hx
  | basis p =>
    induction y using basis_induction b with
    | zero => simp
    | add x x' hx hx' =>
      simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
      linear_combination hx + hx'
    | smul u x hx =>
      simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination u * hx
    | basis q =>
      induction z using basis_induction b with
      | zero => simp
      | add x x' hx hx' =>
        simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
        linear_combination hx + hx'
      | smul u x hx =>
        simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
        linear_combination u * hx
      | basis r => exact h p q r

variable {G : PairingData ι (h+r) (t+s)} {F : Alg G.odd (h+r)} {b : Module.Basis α ℂ L}
  {c : α → ι} (hg : Ghosts G F b c) (hc : 0 < r+s) (hB : G.Consistent F)

include hg hc hB

/-- **Linear forms of the ghosts.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or let the
condition `Charged` on the letters hold, so that only graphs with a single edge join the bulk to the
defect in the vector field. On a defect of odd dimension `λ(c)` defines a theory if and only if the
linear form `λ` vanishes on `[L, L]`. -/
theorem Ghosts.linear_iff (hp : Odd (h+t)) (l : L →ₗ[ℂ] ℂ) (hm : 2 ≤ s ∨ ∃ β, Charged G F
      (restrictOp G (t := t) (∑ a, l (b a) • letters G c a)) β) :
    Oriented.Consistent G F (restrictOp G (∑ a, l (b a) • letters G c a)) ↔
      ∀ x y : L, l ⁅x, y⁆ = 0 := by
  have hO : Homogeneous G.odd (h+t) (∑ a, l (b a) • letters G c a) :=
    Homogeneous.sum _ fun a _ => ((hg.letter_odd a).congr
      (by rw [hp.neg_one_pow, pow_one])).smul _
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_linear hc hB.homogeneous]
  constructor
  · intro h0
    have h1 := class_bulk h0
    rw [map_smul, smul_eq_zero_iff_right (by norm_num)] at h1
    have h2 (p q : α) : l ⁅b p, b q⁆ = 0 := by
      have h3 := (class_bilin_zero_iff G hg.odd hg.injective _).mp h1 p q
      rw [← lie_skew (b q), map_neg] at h3
      linear_combination (1 / 2 : ℂ) * h3
    have h4 : (LieAlgebra.ad ℂ L : L →ₗ[ℂ] Module.End ℂ L).compr₂ l = 0 :=
      b.ext fun p => b.ext fun q => h2 p q
    exact fun x y => LinearMap.congr_fun₂ h4 x y
  · intro h0
    simp only [bilin, h0, zero_smul, Finset.sum_const_zero, smul_zero, map_zero]

/-- **Two-forms of the ghosts.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or let the
condition `Charged` on the letters hold, so that only graphs with a single edge join the bulk to the
defect in the vector field. On a defect of even dimension, for example at a point, `½ ω(c, c)`
defines a theory if and only if the antisymmetric form `ω` is a cocycle of `L`. -/
theorem Ghosts.twoForm_iff (hp : Even (h+t)) {ω : LinearMap.BilinForm ℂ L}
    (hω : ∀ x y, ω x y = -ω y x) (hm : 2 ≤ s ∨ ∃ β, Charged G F
      (restrictOp G (t := t) ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c))) β) :
    Oriented.Consistent G F
        (restrictOp G ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c))) ↔
      ∀ x y z, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := by
  have hO : Homogeneous G.odd (h+t) ((2 : ℂ)⁻¹ • form b ω (letters G c) (letters G c)) :=
    ((bilin_homogeneous _ hg.letter_odd hg.letter_odd).smul _).congr
      (by rw [hp.neg_one_pow, neg_one_sq])
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_twoForm hc hB.homogeneous hω]
  constructor
  · intro h0
    refine cocycle_basis b fun p q u => ?_
    have h1 := class_bulk h0
    rw [map_smul, smul_eq_zero_iff_right (by norm_num)] at h1
    have h2 := cubic_class G hg.injective hg.odd h1 p q u
    have h3 (x y z : L) : ω ⁅x, y⁆ z = -ω ⁅y, x⁆ z := by
      rw [← lie_skew, map_neg, LinearMap.neg_apply]
    rw [h3 (b q) (b p), h3 (b p) (b u), h3 (b u) (b q)] at h2
    linear_combination (1 / 2 : ℂ) * h2
  · intro h0
    have h1 := sum_jacobi (letters G c)
      (fun p q => (anticommute (hg.letter_odd p) (hg.letter_odd q)).trans (neg_one_smul ℂ _))
      (fun p q u => algebraMap ℂ (Alg G.odd (h+r)) (ω ⁅b p, b q⁆ (b u))) fun p q u => by
        rw [← map_add, ← map_add, h0, map_zero]
    have h2 : trilin (fun p q r => ω ⁅b p, b q⁆ (b r)) (letters G c) (letters G c) (letters G c) =
        0 := by
      rw [← h1]
      simp only [trilin, Algebra.smul_def, Algebra.commutes (R := ℂ)]
    rw [h2, smul_zero, map_zero, map_zero]

/-- **Invariant forms and ghosts.** Let `F` define a theory in the bulk, and let `s ≥ 2`, or let the
condition `Charged` on the letters hold, so that only graphs with a single edge join the bulk to the
defect in the vector field. On a defect of odd dimension `B(c, [c, c])` defines a theory for every
invariant form `B` on `L`. -/
theorem Ghosts.threeForm (hp : Odd (h+t)) {B : LinearMap.BilinForm ℂ L}
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hm : 2 ≤ s ∨ ∃ β, Charged G F (restrictOp G (t := t)
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c)))) β) :
    Oriented.Consistent G F (restrictOp G
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c)))) := by
  have hO : Homogeneous G.odd (h+t)
      (form b B (letters G c) (GaugeTheory.bracket b b (letters G c) (letters G c))) :=
    (bilin_homogeneous _ hg.letter_odd hg.square_even).congr
      (by rw [hp.neg_one_pow, Odd.neg_one_pow (by decide)])
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_threeForm hc hB.homogeneous hi, map_zero,
    map_zero]

/-- **Bilinears of the derivatives of the ghosts.** Let `F` define a theory in the bulk, and let `s
≥ 2`, or let the condition `Charged` on the letters hold, so that only graphs with a single edge
join the bulk to the defect in the vector field. On a defect of even dimension `K(∂_z c, ∂_w c)`
defines a theory for every invariant form `K` on `L` and all holomorphic directions `z` and `w`. -/
theorem Ghosts.bilinear (hp : Even (h+t)) (z w : Fin (h+r))
    {K : LinearMap.BilinForm ℂ L} (hK : ∀ x y u, K ⁅x, y⁆ u = K x ⁅y, u⁆)
    (hm : 2 ≤ s ∨ ∃ β, Charged G F (restrictOp G (t := t)
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c)))) β) :
    Oriented.Consistent G F (restrictOp G
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c)))) := by
  have hO : Homogeneous G.odd (h+t)
      (form b K (CubicLevel.del z (letters G c)) (CubicLevel.del w (letters G c))) :=
    (bilin_homogeneous _ (fun p => (hg.letter_odd p).derivative z) fun q =>
      (hg.letter_odd q).derivative w).congr (by rw [hp.neg_one_pow, neg_one_sq])
  rw [consistent_iff hc hB.compatible hB.homogeneous (restrictOp_homogeneous _ hO) hm,
    and_iff_right hB, bulkCharge_restrict, hg.charge_bilinear hc hB.homogeneous z w hK, map_zero,
    map_zero]

end Criteria

end Ghosts

end LocalOperator

end HTProof.Pairing.Examples
end

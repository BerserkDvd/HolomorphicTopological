module

public import HTProof.Analysis.InverseSize
public import HTProof.Uniform.GenusAction

/-!
# The planar limit

Layer D, for statement M3 of `SPEC.md`, section 8. Let there be `m_a + (N + 1) n_a` indices of the type `a`, where
`m_a` of them form a block (`growing`). Let `ħ = λ / (N + 1)` for a fixed even parameter `λ`, the 't Hooft coupling, and
let the test field `φ` be zero for the entries outside the block (`inBlock`).

* `tends_action`: the effective action of the values of a uniform coupling `g` has a finite expansion in powers of
  `1/(N + 1)`. Its limit is the part `W^L_{0,1}(g; nλ)(φ)` of the genus zero with one trace. This is the sum over the
  planar graphs with one new word, and every closed index line of the type `a` has the value `n_a λ`.
* `tends_anomaly`: the same for the left side of the master equation. So the planar action satisfies the planar master
  equation, if `g` defines theories for all sizes (`eta_eq_zero_iff_anomalyAt`).

The reason is the power `ħ^(2k+b-1)` in `action_ev_genus`: only the terms with `k = 0` and `b = 1` have no factor
`1/(N + 1)`. Products of traces and terms with `ħ²` in `g` are allowed.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Graph TensorProduct
open Strings.Lines (sizes)
open scoped Classical

variable {ι A I K σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T : ℕ} {R V : Type} [Ring R]
  [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] {G : PairingData ι H T} {P : Parameters R}

/-! ## Values at sizes which grow -/

section Values

variable (P) (m n : A → ℕ) {lam : R} (hl : P.parity lam = lam)

/-- The even parameters `n_a lam`. -/
def sizeTimes : A → {r : R // P.parity r = r} := fun a => ⟨(n a : ℂ) • lam, by rw [map_smul, hl]⟩

/-- The even parameters `n_a lam + m_a lam / (N + 1)`. -/
def sizeSequence (N : ℕ) : A → {r : R // P.parity r = r} :=
  fun a => ⟨(n a : ℂ) • lam + ((N : ℂ) + 1)⁻¹ • ((m a : ℂ) • lam), by simp only [map_add, map_smul, hl]⟩

/-- The value of a polynomial in the `ν_a` at these parameters has a finite expansion in `1/(N + 1)`. -/
theorem tends_at (z : Boundary A R) : Tends (fun N => Boundary.at P (sizeSequence P m n hl N) z)
    (Boundary.at P (sizeTimes P n hl) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul f r =>
    simp only [Boundary.at_tmul]
    refine Tends.map (LinearMap.mulRight ℂ r) (M := R) (M' := R) ?_
    induction f using MvPolynomial.induction_on with
    | C z =>
      simp only [MvPolynomial.algHom_C]
      exact tends_const _
    | add f g hf hg => simp only [map_add, Subalgebra.coe_add]; exact hf.add hg
    | mul_X f a hf =>
      simp only [map_mul, MvPolynomial.aeval_X, Subalgebra.coe_mul]
      have h1 := (hf.map (LinearMap.mulRight ℂ ((n a : ℂ) • lam))).add
        (hf.map (LinearMap.mulRight ℂ ((m a : ℂ) • lam))).div
      rw [add_zero] at h1
      refine h1.congr fun N => ?_
      change _ * ((n a : ℂ) • lam + ((N : ℂ) + 1)⁻¹ • ((m a : ℂ) • lam)) = _
      rw [mul_add, mul_smul_comm (((N : ℂ) + 1)⁻¹)]
      rfl

/-- The same with a vector space in front. -/
theorem tends_lTensor_at (z : V ⊗[ℂ] Boundary A R) :
    Tends (fun N => (Boundary.at P (sizeSequence P m n hl N)).toLinearMap.lTensor V z)
      ((Boundary.at P (sizeTimes P n hl)).toLinearMap.lTensor V z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul v z => exact (tends_at P m n hl z).map (TensorProduct.mk ℂ V R v)

include hl in
/-- The even loop parameter `lam / (N + 1)`. -/
theorem parity_div (N : ℕ) : P.parity (((N : ℂ) + 1)⁻¹ • lam) = ((N : ℂ) + 1)⁻¹ • lam := by rw [map_smul, hl]

/-- The numbers `ħ N_a` for the sizes `m_a + (N + 1) n_a` and `ħ = lam / (N + 1)`. -/
theorem at_sizes (N : ℕ) : Boundary.at (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
    (boundarySizes (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N)) fun a => m a + (N + 1) * n a) =
      Boundary.at P (sizeSequence P m n hl N) := by
  have h1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  refine congrArg (Boundary.at P) (funext fun a => Subtype.ext ?_)
  change ((m a + (N + 1) * n a : ℕ) : R) * (((N : ℂ) + 1)⁻¹ • lam) =
    (n a : ℂ) • lam + ((N : ℂ) + 1)⁻¹ • ((m a : ℂ) • lam)
  have h2 (k : ℕ) (x : R) : (k : R) * x = (k : ℂ) • x := by rw [Algebra.smul_def, map_natCast]
  rw [h2, smul_smul, smul_smul, ← add_smul]
  refine congrArg (· • lam) ?_
  push_cast
  field_simp
  ring

/-- **The planar limit of a sum over the genus and the number of traces.** At the sizes `m_a + (N + 1) n_a` and at
`ħ = lam / (N + 1)` the sum has a finite expansion in `1/(N + 1)`. The limit is the part of the genus zero with one
trace at `λ_a = n_a lam`. -/
theorem tends_boundaryTotal {y : ℕ →₀ V ⊗[ℂ] Coeff A R} (hy : y 0 = 0) : Tends (fun N : ℕ => boundaryTotal
    (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N)) (fun a => m a + (N + 1) * n a) y)
      (partAt P (sizeTimes P n hl) 0 1 y) := by
  let e (x : ℕ × ℕ) : ℕ := 2 * x.1 + (x.2 - 1)
  let Z (x : ℕ × ℕ) : V ⊗[ℂ] R := (Boundary.at P (sizeTimes P n hl)).toLinearMap.lTensor V (surfaceParts y x)
  have h1 (x : ℕ × ℕ) : Tends (fun N : ℕ => (surfaceValue (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
      (fun a => m a + (N + 1) * n a) x).lTensor V (surfaceParts y x)) (if e x = 0 then Z x else 0) := by
    have h2 (N : ℕ) : (surfaceValue (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
        (fun a => m a + (N + 1) * n a) x).lTensor V (surfaceParts y x) = ((N : ℂ) + 1)⁻¹ ^ e x •
          (LinearMap.mulLeft ℂ (lam ^ e x)).lTensor V
            ((Boundary.at P (sizeSequence P m n hl N)).toLinearMap.lTensor V (surfaceParts y x)) := by
      rw [surfaceValue, at_sizes, LinearMap.lTensor_comp, LinearMap.comp_apply]
      have h3 : LinearMap.mulLeft ℂ ((P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N)).hbar ^ e x) =
          ((N : ℂ) + 1)⁻¹ ^ e x • LinearMap.mulLeft ℂ (lam ^ e x) := LinearMap.ext fun r => by
        change (((N : ℂ) + 1)⁻¹ • lam) ^ e x * r = ((N : ℂ) + 1)⁻¹ ^ e x • (lam ^ e x * r)
        rw [smul_pow, smul_mul_assoc]
      rw [h3, LinearMap.lTensor_smul]
      rfl
    have h4 := (tends_lTensor_at P m n hl (surfaceParts y x)).map ((LinearMap.mulLeft ℂ (lam ^ e x)).lTensor V)
    split_ifs with h
    · refine Eq.mp (congrArg₂ Tends (funext fun N => ?_) ?_) h4
      · rw [h2, h, pow_zero, pow_zero, one_smul]
      · rw [h, pow_zero, LinearMap.mulLeft_one, LinearMap.lTensor_id, LinearMap.id_apply]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact (h4.pow_div k).congr fun N => by rw [h2, hk]
  have h5 := Tends.sum (surfaceParts y).support fun x _ => h1 x
  refine Eq.mp (congrArg₂ Tends (funext fun N => ?_) ?_) h5
  · rw [boundaryTotal_eq]
    rfl
  · have h6 (k : ℕ) : surfaceParts y (k, 0) = 0 := by rw [surfaceParts_apply, hy, map_zero, Finsupp.zero_apply]
    have h7 (x : ℕ × ℕ) (hx : x ≠ (0, 1)) : (if e x = 0 then Z x else 0) = 0 := by
      split_ifs with h
      · obtain ⟨k, b⟩ := x
        change 2 * k + (b - 1) = 0 at h
        obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
        · simp only [Z, h6, map_zero]
        · obtain rfl : k = 0 := by omega
          exact absurd rfl hx
      · rfl
    have h8 : partAt P (sizeTimes P n hl) 0 1 y = Z (0, 1) := rfl
    rw [h8, Finset.sum_eq_single (0, 1) fun x _ hx => h7 x hx]
    · rfl
    · intro h
      simp only [Z, Finsupp.notMem_support_iff.mp h, map_zero, ite_self]

end Values

/-! ## The planar limit of the effective action -/

section Action

variable {τ : I → A} [Fintype I] [Fintype K] (κ : K → A)

/-- The types of the indices of `s` copies of a finite set of indices. -/
def copies (s : ℕ) (x : K × Fin s) : A := κ x.1

omit [Fintype I] in
theorem sizes_copies (s : ℕ) (a : A) : sizes (copies κ s) a = s * sizes κ a := by
  have e : {x // copies κ s x = a} ≃ {k // κ k = a} × Fin s :=
    ⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), fun x => ⟨(x.1.1, x.2), x.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [sizes, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin s), Fintype.card_fin, mul_comm]
  rfl

/-- **The indices of a block and of `s` copies of the set `K`.** -/
abbrev growing (τ : I → A) (κ : K → A) (s : ℕ) : (I × Fin 1) ⊕ (K × Fin s) → A := blockTypes τ (copies κ s) 1

theorem sizes_growing (s : ℕ) : sizes (growing τ κ s) = fun a => sizes τ a + s * sizes κ a :=
  funext fun a => (sizes_blockTypes a).trans (by rw [sizes_copies, one_mul])

/-- **The test field in the block**: it is `φ` for the entries of the block and zero for all other entries. -/
abbrev inBlock (s : ℕ) (φ : TestField (G.matrices q τ).odd H T σ J) :
    TestField (G.matrices q (growing τ κ s)).odd H T σ J := blockField (copies κ s) 1 φ

theorem scaleWords_one : (scaleWords 1 : (ℕ →₀ V) →ₗ[ℂ] (ℕ →₀ V)) = LinearMap.id :=
  Finsupp.lhom_ext fun b x => by rw [scaleWords_single, Nat.cast_one, one_pow, one_smul, LinearMap.id_apply]

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (g : Space q G P (H + T))
  (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L) {lam : R} (hl : P.parity lam = lam)

include hq hL in
/-- **The planar limit.** Let `ħ = lam / (N + 1)`, and let there be `(N + 1) n_a + m_a` indices of the type `a`, where
`m_a` of them form a block. Let the test field be zero outside the block. Then the effective action of the theory of the
matrix entries has a finite expansion in powers of `1/(N + 1)`. The limit is the part `W^L_{0,1}(g; λ)(φ)` of the genus
zero with one trace, at `λ_a = n_a lam`. -/
theorem tends_action : Tends (fun N : ℕ => (G.matrices q (growing τ κ (N + 1))).wickAction
    (inBlock κ (N + 1) φ) (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
      (g.ev (growing τ κ (N + 1)) (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
        (matrices_compatible q (growing τ κ (N + 1)) hG) hd L)
          (g.actionAt φ L (sizeTimes P (sizes κ) hl) 0 1) := by
  have h0 : g.action φ L 0 = 0 := by rw [Space.action, evaluateSum_zero _ (TraceFamily.expansion_zero _ _ _ _ _)]
  refine (tends_boundaryTotal P (sizes τ) (sizes κ) hl h0).congr fun N => ?_
  rw [action_ev hd hG hq g (inBlock κ (N + 1) φ) hL, action_blockField hd hG hq g φ hL, scaleWords_one, sizes_growing]
  rfl

include hq hL in
/-- **The planar limit of the left side of the master equation**, with the same sizes and `ħ`. The limit is its part of
the genus zero with one trace. -/
theorem tends_anomaly : Tends (fun N : ℕ => (G.matrices q (growing τ κ (N + 1))).wickDefect
    (inBlock κ (N + 1) φ) (P.atLoop (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
      (g.ev (growing τ κ (N + 1)) (((N : ℂ) + 1)⁻¹ • lam) (parity_div P hl N))
        (matrices_compatible q (growing τ κ (N + 1)) hG) hd L)
          (g.anomalyAt φ L (sizeTimes P (sizes κ) hl) 0 1) := by
  have h0 : g.anomaly φ L 0 = 0 := by rw [Space.anomaly, evaluateSum_zero _ (TraceFamily.expansion_zero _ _ _ _ _)]
  refine (tends_boundaryTotal P (sizes τ) (sizes κ) hl h0).congr fun N => ?_
  rw [anomaly_ev hd hG hq g (inBlock κ (N + 1) φ) hL, anomaly_blockField hd hG hq g φ hL, scaleWords_one, sizes_growing]
  rfl

end Action

end HTProof.Uniform
end

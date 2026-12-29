module

public import HTProof.Fields.AddedPotential
public import HTProof.Fields.FieldVariation

/-!
# Two topological directions as a holomorphic direction

Layers F and D, for statement D22 of `SPEC.md`. A theory on `ℂ^H × ℝ^T` with `T ≥ 2` can be written
as a theory on `ℂ^(H+1) × ℝ^(T-2)`: two topological directions become the real and the imaginary
part of a holomorphic coordinate `z`. This is needed for a defect whose plane contains the two
directions, if there are fields on the defect which are holomorphic in `z`.

**The converted theory.** The old theory has fields `φ^i` with the pairing `⟨φ^i, φ^j⟩` and a
density `F`. The BRST variation is `𝒬 φ^j = ∑_i ⟨φ^i, φ^j⟩ E_i F`, where `E_i` is the variational
derivative (`PairingData.fieldVariation`). The converted theory (`PairingData.converted`) has a
field `X^j` with a momentum `b_j` for each field `φ^j`, and the density

  `F_κ = ∑_j b_j 𝒬 X^j + (κ/2) ∑_(i,j) ω_(ij) X^i ∂_z X^j`.

Here `𝒬 X^j` is the operator `𝒬 φ^j` with the fields `X` in place of `φ` (`intoConverted`). The
matrix `ω` is the inverse of the pairing, up to signs (`PairingData.Kinetic`). It exists if the
pairing is nondegenerate (`PairingData.exists_kinetic`). The number `κ` is arbitrary.

**Interpretation.** That the converted theory is the old one in another gauge is not a theorem here.
The reason is the following. A field of the old theory is a superfield. In the new coordinates it is
`φ = X + dz b`, where `X` and `b` do not contain `dz`. The kinetic term of the old theory is
`½ ∑ (-1)^|φ^i| ω_(ij) φ^i dφ^j`, up to a common sign. Its terms without `∂_z` are the kinetic term
of the converted theory. So the momenta `b_j` are linear combinations of the components along `dz`.
The term `½ ∑ ω_(ij) X^i ∂_z X^j` is an interaction. The component of `F(X + dz b)` along `dz` is
the interaction `∑_j b_j 𝒬 X^j`, up to total derivatives (`PairingData.localClass_dzPart`). The
relative signs do not matter: the map `X^j ↦ (-1)^|X^j| X^j`, `b_j ↦ (-1)^|X^j| b_j` preserves the
pairing and changes the sign of `∑_j b_j 𝒬 X^j`, and `κ` is arbitrary. With the measure `dz/(2πi)`
of `SPEC.md` and the same `ħ` the old theory has `κ = ± 2πi` for every choice of the coordinate `z`.
In the old theory the last term is not multiplied by the coupling parameter `x` of `F`. The map
`X ↦ x X`, `b ↦ x⁻¹ b` preserves the pairing. After it a cubic density `F` has the coefficient `x`,
and the last term has the coefficient `κ x²`. This is the case `k = κ x²` of
`PairingData.converted_eta`.

**The theorems.** Let `H' + T' + 1 = H + T`, for example `H' = H+1` and `T' = T-2`.

* `PairingData.Consistent.converted`: if `F` defines a theory, then `F_κ` defines a theory for every
  `κ`. Only the classical master equation of `F` is used (`PairingData.converted_consistent`).
* `PairingData.converted_eta`: the coefficient of the kinetic term can be independent of the
  coupling parameter: `F_0 ⊗ x + ½ ω(X, ∂_z X) ⊗ k` is a zero of the vector field for all small even
  parameters `x` and `k`.

These theorems are in `ConvertedLoops.lean`. In this file it is proved that `𝒬² = 0` for the
converted theory (`PairingData.converted_charge`), and that the kinetic term makes no difference
(`PairingData.converted_consistent_iff`, `PairingData.converted_eta_of_zero`). For `T' ≥ 1` this is
enough. For `T' = 0` there can be terms with one loop. They cancel for `F_0`, and this is proved in
`ConvertedLoops.lean`.

The theorems hold for every embedding `u` of the old holomorphic directions into the new ones and
for every direction `z`. In the interpretation `z` is the one new direction which is not an old one.
For a defect with `h` old holomorphic directions along it and `r` normal to it one takes the
embedding `oldDirection h r`, and `z` is the last direction along the defect
(`range_oldDirection`).

**Two general facts** are used.

* If `F` solves the classical master equation, then `𝒬² = 0` on the fields
  (`PairingData.fieldVariation_square` in `FieldVariation.lean`).
* A density `O` without momenta can be added to a theory which is linear in its momenta if and only
  if `𝒬 O` is a total derivative, up to a constant (`AddedPotential.lean`).

**Sources.** That a theory can be seen in this way is stated for all topological-holomorphic
theories by Gwilliam–Rabinovich–Williams (arXiv:2107.06734, section 2.1 and Remark 4). Earlier
examples are in Costello (arXiv:1111.4234v3, section 12.4, and arXiv:1303.2632, section 5.1), Li
(arXiv:1612.01292, section 3.7), Gwilliam–Williams (arXiv:1910.05230, section 1.1) and
Elliott–Williams (arXiv:2008.02302, Lemma 3.6). For holomorphic boundary conditions Costello–Gaiotto
(arXiv:1804.06460, sections 2.2 and 2.3) suggest it, and Gwilliam–Williams (section 6),
Brunner–Lavdas–Saberi (arXiv:2110.15257, section 3) and Garner (arXiv:2204.02997, sections 3 and 4)
use it. Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Mismatching Twists and a Non-Renormalization
Theorem") propose it for such defects. Results on existence are listed in `ConvertedLoops.lean`.

**The proofs.** On the operators in the fields `X` the charge of the converted theory is the old
BRST operator (`PairingData.converted_charge_apply`). The matrix `ω` is such that the charge of the
kinetic term is `∑_k ∂_z X^k E_k F`, up to total derivatives, and this is the total derivative
`∂_z F` (`PairingData.kineticTerm_closed`). In a graph with a loop every vertex has a momentum, so a
density without momenta does not occur in the terms with loops (`PairingData.finiteEta_loops`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

namespace PairingData

/-! ### The kinetic term of the new direction -/

section Kinetic

variable {ι : Type} [Fintype ι] {H T : ℕ}

/-- **The matrix `ω`** of the term `½ ∑ ω_(ij) X^i ∂_z X^j`. Up to signs it is the inverse of the
matrix of the pairing: `∑_i ⟨φ^k, φ^i⟩ ω_(ij) = ± δ_(kj)`. The kinetic term of the old theory is
`½ ∑ (-1)^|φ^i| ω_(ij) φ^i dφ^j`, up to a sign. The factor `(-1)^|φ^i|` arises because the `dz` in
`d = d' + dz ∂_z` moves past `φ^i`. -/
structure Kinetic (G : PairingData ι H T) where
  matrix : ι → ι → ℂ
  inverse : ∀ k j, ∑ i, G.pair k i * matrix i j =
    if k = j then (-1) ^ ((G.odd k).toNat * (H + T + 1)) else 0

/-- There is such a matrix if the pairing is nondegenerate. -/
theorem exists_kinetic (G : PairingData ι H T) (hn : G.Nondegenerate) : Nonempty G.Kinetic := by
  let P : Matrix ι ι ℂ := G.pair
  let s (k : ι) : ℂ := (-1) ^ ((G.odd k).toNat * (H + T + 1))
  have h1 : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
    rintro ⟨v, hv, h⟩
    exact hv (hn v (congrFun h))
  refine ⟨⟨P⁻¹ * Matrix.diagonal s, fun k j => ?_⟩⟩
  have h2 : P * (P⁻¹ * Matrix.diagonal s) = Matrix.diagonal s := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ h1, one_mul]
  exact (congrFun₂ h2 k j).trans (Matrix.diagonal_apply s k j)

/-- The contraction of a sum with a row or a column of the inverse matrix. -/
theorem sum_contract {M : Type*} [AddCommGroup M] [Module ℂ M] {a : ι → ℂ} {p : ι → ι → ℂ}
    {s : ι → ℂ} {j : ι} (h : ∀ k, ∑ i, p k i * a i = if k = j then s k else 0) (v : ι → M) :
    ∑ i, a i • ∑ k, p k i • v k = s j • v j := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, mul_comm (a _), h, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

namespace Kinetic

variable {G : PairingData ι H T} (K : G.Kinetic)

/-- The matrix of the kinetic term is also an inverse on the other side. -/
theorem inverse_left (i k : ι) :
    ∑ j, G.pair j k * (K.matrix i j * (-1) ^ ((G.odd j).toNat * (H + T + 1))) =
      if k = i then 1 else 0 := by
  let P : Matrix ι ι ℂ := G.pair
  let W : Matrix ι ι ℂ := K.matrix
  let s (k : ι) : ℂ := (-1) ^ ((G.odd k).toNat * (H + T + 1))
  have h1 : P * W = Matrix.diagonal s := Matrix.ext fun k j =>
    (K.inverse k j).trans (Matrix.diagonal_apply s k j).symm
  have h2 : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun k => negOne_sq _)
  have h3 : W * Matrix.diagonal s * P = 1 := by
    rw [mul_eq_one_comm, ← mul_assoc, h1, h2]
  refine Eq.trans ?_ ((congrFun₂ h3 i k).trans (Matrix.one_apply.trans (if_congr eq_comm rfl rfl)))
  exact Finset.sum_congr rfl fun j _ =>
    (mul_comm _ _).trans (congrArg (· * _) (Matrix.mul_diagonal s W i j).symm)

/-- Two fields which are joined by the kinetic term have together the parity of `H+T+1`. -/
theorem parity (hd : 0 < H + T) {i j : ι} (h : K.matrix i j ≠ 0) :
    (-1 : ℂ) ^ ((G.odd i).toNat + (G.odd j).toNat) = (-1) ^ (H + T + 1) := by
  let c : ℂ := (-1) ^ (H + T + 1)
  let e (k : ι) : ℂ := (-1) ^ (G.odd k).toNat
  have he (k : ι) : e k * e k = 1 := negOne_sq _
  have h1 (k i : ι) : G.pair k i * e i = c * e k * G.pair k i := by
    by_cases h0 : G.pair k i = 0
    · rw [h0, zero_mul, mul_zero]
    · have hp : e k * e i = c := by
        rw [← pow_add, G.parity k i h0]
        obtain ⟨d, hd⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
        change _ = (-1 : ℂ) ^ (H + T + 1)
        rw [hd, Nat.add_sub_cancel, pow_succ, pow_succ]
        ring
      linear_combination G.pair k i * (e k * hp - e i * he k)
  -- the entries of the wrong parity are annihilated by the pairing
  have h2 (k : ι) : ∑ i, G.pair k i • ((c - e i * e j) * K.matrix i j) = 0 := by
    have h3 (i : ι) : G.pair k i • ((c - e i * e j) * K.matrix i j) =
        c * (1 - e k * e j) * (G.pair k i * K.matrix i j) := by
      rw [smul_eq_mul]
      linear_combination -(e j * K.matrix i j) * h1 k i
    simp only [h3]
    rw [← Finset.mul_sum, K.inverse]
    split_ifs with hk
    · rw [hk, he, sub_self, mul_zero, zero_mul]
    · rw [mul_zero]
  have h3 := sum_contract (K.inverse_left i) fun i => (c - e i * e j) * K.matrix i j
  simp only [h2, smul_zero, Finset.sum_const_zero, one_smul] at h3
  rw [pow_add]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_right h)).symm

/-- The product with the transposed matrix of the pairing. -/
theorem inverse_transpose (hd : 0 < H + T) (hG : G.fields.Compatible) (i k : ι) :
    ∑ j, G.pair k j * K.matrix i j = if k = i then -(-1) ^ (G.odd k).toNat else 0 := by
  have h1 (j : ι) : G.pair k j * K.matrix i j = -(-1) ^ (G.odd k).toNat *
      (G.pair j k * (K.matrix i j * (-1) ^ ((G.odd j).toNat * (H + T + 1)))) := by
    have hc : G.pair k j = (-1 : ℂ) ^ (H + T) * exchange G.odd j k * G.pair j k := hG j k
    by_cases h0 : G.pair j k = 0
    · rw [hc, h0, mul_zero, zero_mul, zero_mul, mul_zero]
    · have hp := G.parity j k h0
      obtain ⟨d, hd⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel] at hp
      have h2 : (-1 : ℂ) ^ (d + 1) * (-1) ^ ((G.odd j).toNat * (G.odd k).toNat) =
          -(-1) ^ (G.odd k).toNat * (-1) ^ ((G.odd j).toNat * (d + 1 + 1)) := by
        revert hp
        cases G.odd j <;> cases G.odd k <;> intro hp <;> simp [pow_succ] at hp ⊢ <;> simp [← hp]
      rw [hc, exchange_eq, hd, h2]
      ring
  simp only [h1]
  rw [← Finset.mul_sum, K.inverse_left, mul_ite, mul_one, mul_zero]

end Kinetic

end Kinetic

/-! ### The converted theory -/

section Converted

variable {ι : Type} [Fintype ι] {H T H' T' : ℕ} {G : PairingData ι H T} (K : G.Kinetic)
  (u : Fin H ↪ Fin H') (z : Fin H')

/-- **The kinetic term of the new holomorphic direction** `z`, `½ ∑ ω_(ij) X^i ∂_z X^j`. -/
def kineticTerm (T' : ℕ) : Alg (cotangentOdd H' T' G.odd) H' :=
  (2 : ℂ)⁻¹ • ∑ i, ∑ j, K.matrix i j •
    (jet _ (.inl i) 0 * (derivatives _ H').D z (jet _ (.inl j) 0))

theorem kineticTerm_parity (hd : H' + T' + 1 = H + T) :
    Homogeneous (cotangentOdd H' T' G.odd) (H' + T') (kineticTerm K z T') := by
  refine (Homogeneous.sum _ fun i _ => Homogeneous.sum _ fun j _ => ?_).smul _
  by_cases h0 : K.matrix i j = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · let o := cotangentOdd H' T' G.odd
    refine (((homogeneous_jet o (.inl i) 0).mul
      ((homogeneous_jet o (.inl j) 0).derivative z)).congr ?_).smul _
    refine (K.parity (by omega) h0).trans ?_
    rw [← hd, pow_succ, pow_succ, mul_assoc, neg_mul_neg, one_mul, mul_one]

theorem kineticTerm_base : kineticTerm K z T' ∈ baseJets H' T' G.odd := by
  refine Subalgebra.smul_mem _ (sum_mem fun i _ => sum_mem fun j _ => ?_) _
  refine Subalgebra.smul_mem _ (mul_mem (baseJets_jet i 0) ?_) _
  rw [step]
  exact baseJets_jet j _

/-- **The converted theory.** Two topological directions become the holomorphic direction `z`. For
every field `φ^j` there are the field `X^j` and its momentum `b_j`, and the density is
`∑_j b_j 𝒬 X^j + (κ/2) ∑ ω_(ij) X^i ∂_z X^j`. -/
def converted (hd : H' + T' + 1 = H + T) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)
    (κ : ℂ) : MomentumData H' T' G.odd where
  Q j := intoConverted G.odd u T' (G.fieldVariation F j)
  W := κ • kineticTerm K z T'
  baseQ _ := intoConverted_base _ u T' _
  baseW := Subalgebra.smul_mem _ (kineticTerm_base K z) _
  parityQ j := (G.fieldVariation_parity (by omega) hF j).intoConverted u T'
  parityW := (kineticTerm_parity K z hd).smul _

variable (hd : H' + T' + 1 = H + T) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)

/-- **The components of the fields along `dz`.** In `φ^k = X^k + dz b^k` the component `b^k` is, up
to a constant factor, the linear combination `∑_a ⟨φ^k, φ^a⟩ b_a` of the momenta. -/
def dzPart (G : PairingData ι H T) (H' T' : ℕ) : ι ⊕ ι → Alg (cotangentOdd H' T' G.odd) H' :=
  Sum.elim (fun k => ∑ a, G.pair k a • jet _ (.inr a) 0) fun _ => 0

theorem dzPart_parity (G : PairingData ι H T) (hd : H' + T' + 1 = H + T) (h : 0 < H' + T')
    (i : ι ⊕ ι) : Homogeneous (cotangent H' T' G.odd).odd
      (((cotangent H' T' G.odd).odd i).toNat + 1) (dzPart G H' T' i) := by
  rcases i with k | a
  · refine Homogeneous.sum _ fun a _ => ?_
    by_cases h0 : G.pair k a = 0
    · rw [h0, zero_smul]
      exact Homogeneous.zero
    · refine ((homogeneous_jet (cotangent H' T' G.odd).odd (.inr a) 0).congr ?_).smul _
      obtain ⟨d, hd'⟩ : ∃ d, H' + T' = d + 1 := ⟨H' + T' - 1, by omega⟩
      have h1 : (cotangent H' T' G.odd).pair (.inr a) (.inl a) ≠ 0 := by
        change (if a = a then (1 : ℂ) else 0) ≠ 0
        rw [ite_eq_left rfl]
        exact one_ne_zero
      have h2 : (-1 : ℂ) ^ ((cotangent H' T' G.odd).odd (.inr a)).toNat * (-1) ^ (G.odd a).toNat =
          (-1) ^ d := by
        rw [← pow_add]
        exact ((cotangent H' T' G.odd).parity _ _ h1).trans (by rw [hd', Nat.add_sub_cancel])
      have h3 := G.parity k a h0
      rw [show H + T - 1 = d + 1 by omega, pow_add, pow_succ, ← h2] at h3
      change _ = (-1 : ℂ) ^ ((G.odd k).toNat + 1)
      refine mul_right_cancel₀ (pow_ne_zero (G.odd a).toNat (by norm_num : (-1 : ℂ) ≠ 0)) ?_
      rw [pow_succ]
      linear_combination h3
  · exact Homogeneous.zero

/-- **The interaction is the component of `F(X + dz b)` along `dz`**, up to total derivatives. This
component is the variation of `F(X)` by the odd vector field `X^k ↦ b^k`. -/
theorem localClass_dzPart : (cotangent H' T' G.odd).localClass
    ((cotangent H' T' G.odd).evolution (dzPart G H' T')
      (dzPart_parity G hd (Nat.add_pos_left z.pos T')) (intoConverted G.odd u T' F)) =
        (cotangent H' T' G.odd).localClass (converted K u z hd hF 0).density := by
  let C := cotangent H' T' G.odd
  have h2 (k : ι) : euler C.odd (.inr k) (intoConverted G.odd u T' F) = 0 :=
    euler_base (intoConverted_base _ u T' F) k
  have h3 (k : ι) : euler C.odd (.inl k) (intoConverted G.odd u T' F) =
      intoConverted G.odd u T' (euler G.odd k F) := euler_intoConverted _ u T' k F
  have h4 : (converted K u z hd hF 0).density = ∑ a, jet C.odd (.inr a) 0 *
      intoConverted G.odd u T' (G.fieldVariation F a) :=
    (congrArg (_ + ·) (zero_smul _ _)).trans (add_zero _)
  rw [C.localClass_vary, Fintype.sum_sum_type, h4]
  simp only [h2, h3, mul_zero, map_zero, Finset.sum_const_zero, add_zero, dzPart, Sum.elim_inl,
    fieldVariation, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm]
  exact Finset.sum_comm

/-- The charge of the converted theory on the image of an operator is the image of its BRST
variation. -/
theorem converted_charge_apply (κ : ℂ) (x : Alg G.odd H) :
    (converted K u z hd hF κ).charge (intoConverted G.odd u T' x) = intoConverted G.odd u T'
      (G.evolution (G.fieldVariation F) (G.fieldVariation_parity (by omega) hF) x) :=
  G.derivation_intoConverted u _ _ (fun _ => rfl) x

/-- `𝒬² = 0` on the fields of the converted theory, if this holds in the old theory. It holds there
if `F` solves the classical master equation (`fieldVariation_square`). -/
theorem converted_charge (hQ : ∀ j, G.evolution (G.fieldVariation F)
    (G.fieldVariation_parity (by omega) hF) (G.fieldVariation F j) = 0) (κ : ℂ) (j : ι) :
    (converted K u z hd hF κ).charge ((converted K u z hd hF κ).Q j) = 0 :=
  (converted_charge_apply K u z hd hF κ _).trans ((congrArg _ (hQ j)).trans (map_zero _))

/-- The sum `∑ ∂_z X^k E_k F` is the total derivative `∂_z F`, up to other total derivatives. -/
theorem sum_derivative_euler (F : Alg G.odd H) :
    ∑ k, (cotangent H' T' G.odd).localClass ((derivatives _ H').D z (jet _ (.inl k) 0) *
      intoConverted G.odd u T' (euler G.odd k F)) = 0 := by
  let C := cotangent H' T' G.odd
  have hV (i : ι ⊕ ι) : Homogeneous C.odd ((C.odd i).toNat + 0)
      ((derivatives _ H').D z (jet C.odd i 0)) := (homogeneous_jet C.odd i 0).derivative z
  have h1 := C.localClass_vary _ hV (intoConverted G.odd u T' F)
  have h2 (k : ι) : euler C.odd (.inr k) (intoConverted G.odd u T' F) = 0 :=
    euler_base (intoConverted_base _ u T' F) k
  have h3 (k : ι) : euler C.odd (.inl k) (intoConverted G.odd u T' F) =
      intoConverted G.odd u T' (euler G.odd k F) := euler_intoConverted _ u T' k F
  rw [evolution_total, C.localClass_derivative, Fintype.sum_sum_type] at h1
  simp only [h2, h3, mul_zero, map_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1.symm

/-- **The kinetic term is BRST closed**, up to a total derivative. By the definition of `ω` its
charge is `∑ ∂_z X^k E_k F`, up to total derivatives. -/
theorem kineticTerm_closed (hG : G.fields.Compatible) (κ : ℂ) :
    (cotangent H' T' G.odd).localClass ((converted K u z hd hF κ).charge (kineticTerm K z T')) =
      0 := by
  let C := cotangent H' T' G.odd
  let D := converted K u z hd hF κ
  let X (i : ι) : Alg C.odd H' := jet C.odd (.inl i) 0
  let e (i : ι) : Alg C.odd H' := (derivatives C.odd H').D z (X i)
  let E (k : ι) : Alg C.odd H' := intoConverted G.odd u T' (euler G.odd k F)
  let s (k : ι) : ℂ := (-1) ^ (G.odd k).toNat
  have h0 : ∑ k, C.localClass (e k * E k) = 0 := sum_derivative_euler u z F
  have hX (i : ι) : D.charge (X i) = ∑ k, G.pair k i • E k := by
    refine (D.charge_jet i 0).trans ((iterD_zero _ _).trans ((map_sum _ _ _).trans ?_))
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  -- the charge of one summand, with the derivative moved to the field
  have h1 (i j : ι) : C.localClass (D.charge (X i * e j)) = (∑ k, G.pair k i •
      C.localClass (E k * e j)) - s i • ∑ k, G.pair k j • C.localClass (e i * E k) := by
    have h2 : D.charge (e j) = (derivatives C.odd H').D z (D.charge (X j)) :=
      (congrArg D.charge (iterD_single C.odd z (X j)).symm).trans
        ((D.charge_iterD _ (X j)).trans (iterD_single C.odd z _))
    have h3 (k : ι) : C.localClass (X i * (derivatives C.odd H').D z (E k)) =
        -C.localClass (e i * E k) := by
      have h := C.localClass_derivative z (X i * E k)
      rw [Derivatives.leibniz, map_add] at h
      exact eq_neg_of_add_eq_zero_right h
    have h4 : twist C.odd 1 (X i) = s i • X i := by
      rw [twist_homogeneous 1 (homogeneous_jet C.odd (.inl i) 0), one_mul]
      rfl
    rw [show D.charge (X i * e j) = _ from D.charge_mul (X i) (e j), h2, h4, hX, hX]
    simp only [map_add, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, h3, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg, Finset.smul_sum]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => smul_comm _ _ _))
  -- the sums over the matrix of the kinetic term
  have h2 (j : ι) : ∑ i, K.matrix i j • ∑ k, G.pair k i • C.localClass (E k * e j) =
      C.localClass (e j * E j) := by
    refine (sum_contract (fun k => K.inverse k j) _).trans ?_
    have h3 : E j * e j = (-1 : ℂ) ^ ((G.odd j).toNat * (H + T + 1)) • (e j * E j) := by
      refine (homogeneous_commute ((hF.euler j).intoConverted u T')
        ((homogeneous_jet C.odd (.inl j) 0).derivative z)).trans (congrArg (· • _) ?_)
      change (-1 : ℂ) ^ ((H + T + (G.odd j).toNat) * (G.odd j).toNat) = _
      cases G.odd j <;> simp
    rw [h3, map_smul, smul_smul, negOne_sq, one_smul]
  have h3 (i : ι) : ∑ j, K.matrix i j • s i • ∑ k, G.pair k j • C.localClass (e i * E k) =
      -C.localClass (e i * E i) := by
    simp only [smul_comm (K.matrix i _) (s i), ← Finset.smul_sum]
    rw [sum_contract (K.inverse_transpose (by omega) hG i), smul_smul, mul_neg, negOne_sq,
      neg_one_smul]
  have h4 : C.localClass (D.charge (kineticTerm K z T')) = (2 : ℂ)⁻¹ • ∑ i, ∑ j,
      K.matrix i j • C.localClass (D.charge (X i * e j)) := by
    rw [kineticTerm]
    simp only [map_smul, map_sum]
    rfl
  refine h4.trans (smul_eq_zero_of_right _ ?_)
  simp only [h1, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_congr rfl fun i _ => h3 i,
    Finset.sum_neg_distrib, h0, neg_zero, sub_zero]

/-- A change of the coefficient `κ` adds a multiple of the kinetic term to the density. -/
theorem converted_density (κ κ' : ℂ) : (converted K u z hd hF κ').density =
    (converted K u z hd hF κ).density + (κ' - κ) • kineticTerm K z T' := by
  refine Eq.trans (congrArg (_ + ·) ?_) (add_assoc _ _ _).symm
  change κ' • kineticTerm K z T' = κ • _ + (κ' - κ) • _
  module

/-- **The kinetic term of the new direction makes no difference** for the existence of the converted
theory. -/
theorem converted_consistent_iff (hG : G.fields.Compatible) (κ κ' : ℂ) :
    (cotangent H' T' G.odd).Consistent (converted K u z hd hF κ).density ↔
      (cotangent H' T' G.odd).Consistent (converted K u z hd hF κ').density := by
  have key (κ κ' : ℂ) (h : (cotangent H' T' G.odd).Consistent (converted K u z hd hF κ).density) :
      (cotangent H' T' G.odd).Consistent (converted K u z hd hF κ').density := by
    rw [converted_density K u z hd hF κ κ']
    refine ((converted K u z hd hF κ).consistent_add_iff h
      (Subalgebra.smul_mem _ (kineticTerm_base K z) _) ((kineticTerm_parity K z hd).smul _)).mpr ?_
    rw [map_smul, map_smul, kineticTerm_closed K u z hd hF hG, smul_zero]
  exact ⟨key κ κ', key κ' κ⟩

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x k : R} (hx : x ∈ P.ideal)
  (hx' : P.parity x = x) (hk : k ∈ P.ideal) (hk' : P.parity k = k)

/-- **An independent coefficient of the kinetic term.** If the density without the kinetic term of
the new direction defines a theory, one can add the kinetic term with any small even coefficient `k`
which is independent of the coupling parameter `x`. -/
theorem converted_eta_of_zero (hG : G.fields.Compatible)
    (h0 : (cotangent H' T' G.odd).Consistent (converted K u z hd hF 0).density) :
    (cotangent H' T' G.odd).eta h0.pos h0.compatible P
      ((cotangent H' T' G.odd).coupling P h0.homogeneous hx hx' +
        (cotangent H' T' G.odd).coupling P (kineticTerm_parity K z hd) hk hk') = 0 := by
  refine Subtype.ext (((converted K u z hd hF 0).eta_add_base (kineticTerm_base K z)
    (kineticTerm_parity K z hd) h0.pos P hx hx' hk hk').trans ?_)
  rw [kineticTerm_closed K u z hd hF hG, zero_tmul, smul_zero, add_zero]
  exact congrArg Subtype.val (h0.eta P hx hx')

end Converted

end PairingData

/-! ### A defect whose plane contains the new direction -/

section OldDirections

variable (h r : ℕ)

/-- **The old directions for a defect whose plane contains the new direction.** The defect has `h`
old holomorphic directions, and `r` directions are normal to it. In the new space the directions
along the defect are the `h` old ones and the new one, `z = Fin.castAdd r (Fin.last h)`. -/
def oldDirection : Fin (h + r) ↪ Fin (h + 1 + r) where
  toFun a := ⟨if a.val < h then a.val else a.val + 1, by split_ifs <;> omega⟩
  inj' a b hab := by
    have h1 := congrArg Fin.val hab
    dsimp only at h1
    ext
    split_ifs at h1 <;> omega

/-- An old direction along the defect. -/
theorem oldDirection_castAdd (a : Fin h) :
    oldDirection h r (Fin.castAdd r a) = Fin.castAdd r a.castSucc :=
  Fin.ext (ite_eq_left a.isLt)

/-- A direction normal to the defect. -/
theorem oldDirection_natAdd (b : Fin r) :
    oldDirection h r (Fin.natAdd h b) = Fin.natAdd (h + 1) b :=
  Fin.ext ((ite_eq_right (by simp)).trans (add_right_comm h b.val 1))

/-- The directions of the new space are the old ones and the last direction along the defect. -/
theorem range_oldDirection : Set.range (oldDirection h r) = {Fin.castAdd r (Fin.last h)}ᶜ := by
  ext c
  rw [Set.mem_range, Set.mem_compl_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩ h1
    have h2 : (if a.val < h then a.val else a.val + 1) = h := congrArg Fin.val h1
    split_ifs at h2 <;> omega
  · intro hc
    induction c using Fin.addCases with
    | left c =>
      induction c using Fin.lastCases with
      | last => exact absurd rfl hc
      | cast a => exact ⟨_, oldDirection_castAdd h r a⟩
    | right b => exact ⟨_, oldDirection_natAdd h r b⟩

end OldDirections

end HTProof.Pairing.Operator
end

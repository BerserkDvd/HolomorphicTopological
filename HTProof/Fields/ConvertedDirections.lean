module

public import HTProof.Fields.AddedPotential
public import HTProof.Fields.LetterSubstitution

/-!
# Two topological directions as a holomorphic direction

Layers F and D, for statement D22 of `SPEC.md`. A theory on `ℂ^H × ℝ^T` with `T ≥ 2` can be written
as a theory on `ℂ^(H+1) × ℝ^(T-2)`: two topological directions become the real and the imaginary
part of a holomorphic coordinate `z`. This is needed for a defect whose plane contains the two
directions, if there are fields on the defect which are holomorphic in `z`. The construction is from
Gaiotto–Kulp–Wu, arXiv:2403.13049, section "Mismatching Twists and a Non-Renormalization Theorem".

**The converted theory.** The old theory has fields `φ^i` with the pairing `⟨φ^i, φ^j⟩` and a
density `F`. The BRST variation is `𝒬 φ^j = ∑_i ⟨φ^i, φ^j⟩ E_i F`, where `E_i` is the variational
derivative (`PairingData.fieldCharge`). The converted theory (`PairingData.converted`) has a field
`X^j` with a momentum `b_j` for each field `φ^j`, and the density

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

* If `F` solves the classical master equation, then `𝒬 E_i F = 0` for all `i`, and so `𝒬² = 0` on
  the fields (`PairingData.charge_euler`, `PairingData.fieldCharge_square`).
* A density `O` without momenta can be added to a theory which is linear in its momenta if and only
  if `𝒬 O` is a total derivative, up to a constant (`AddedPotential.lean`).

**The proofs.** On the operators in the fields `X` the charge of the converted theory is the old
BRST operator (`PairingData.converted_charge_apply`). The matrix `ω` is such that the charge of the
kinetic term is `∑_k ∂_z X^k E_k F`, up to total derivatives, and this is the total derivative
`∂_z F` (`PairingData.kineticTerm_closed`). In a graph with a loop every vertex has a momentum, so a
density without momenta does not occur in the terms with loops (`PairingData.finiteEta_loops`). For
`𝒬 E_i F = 0` let `ε^i` be additional letters without pairings, and let `δ` be the vector field
`φ^i ↦ ε^i`. The comparison of `δ 𝒬 F` with `𝒬 δ F` shows that `∑_i ± ε^i 𝒬 E_i F` is a total
derivative (`PairingData.sum_variation_euler`), and its variational derivatives in the `ε^i` are
`± 𝒬 E_i F`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul TensorProduct
open scoped Classical

/-! ### Operators in the new directions -/

section Operators

variable {ι : Type} {H T H' : ℕ} (odd : ι → Bool) (u : Fin H ↪ Fin H') (T' : ℕ)

/-- The orders `p` of the derivatives in the old directions, as orders in the new directions. The
old direction `a` becomes `u a`. -/
def newOrder (p : Fin H → ℕ) : Fin H' → ℕ := Function.extend u p 0

theorem newOrder_apply (p : Fin H → ℕ) (a : Fin H) : newOrder u p (u a) = p a :=
  u.injective.extend_apply _ _ _

theorem newOrder_other (p : Fin H → ℕ) {c : Fin H'} (hc : c ∉ Set.range u) :
    newOrder u p c = 0 := Function.extend_apply' _ _ _ hc

theorem newOrder_zero : newOrder u 0 = 0 := by
  funext c
  by_cases hc : c ∈ Set.range u
  · obtain ⟨a, rfl⟩ := hc
    exact newOrder_apply u 0 a
  · exact newOrder_other u 0 hc

theorem newOrder_step (p : Fin H → ℕ) (a : Fin H) :
    newOrder u (p + Pi.single a 1) = newOrder u p + Pi.single (u a) 1 := by
  funext c
  by_cases hc : c ∈ Set.range u
  · obtain ⟨b, rfl⟩ := hc
    simp [newOrder_apply, Pi.single_apply]
  · have h : c ≠ u a := fun h => hc ⟨a, h.symm⟩
    simp [newOrder_other u _ hc, h]

theorem newOrder_sum (p : Fin H → ℕ) : ∑ c, newOrder u p c = ∑ a, p a :=
  (Fintype.sum_of_injective u u.injective p _ (fun _ hc => newOrder_other u p hc)
    fun a => (newOrder_apply u p a).symm).symm

/-- **The operators in the fields `φ^i` as operators in the fields `X^i`** on a space with other
directions. The old holomorphic direction `a` becomes `u a`. -/
def intoConverted : Alg odd H →ₐ[ℂ] Alg (cotangentOdd H' T' odd) H' :=
  Operator.lift odd (fun i p => jet _ (.inl i) (newOrder u p)) fun i j _ _ =>
    commute (cotangentOdd H' T' odd) (.inl i) (.inl j) _ _

theorem intoConverted_jet (i : ι) (p : Fin H → ℕ) : intoConverted odd u T' (jet odd i p) =
    jet (cotangentOdd H' T' odd) (.inl i) (newOrder u p) := lift_jet _ _ _ i p

/-- The derivative in the direction `a` becomes the derivative in the direction `u a`. -/
theorem intoConverted_derivative (a : Fin H) (x : Alg odd H) :
    intoConverted odd u T' ((derivatives odd H).D a x) =
      (derivatives _ H').D (u a) (intoConverted odd u T' x) := by
  induction x using Operator.induction with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p => rw [step, intoConverted_jet, intoConverted_jet, step, newOrder_step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem intoConverted_iterD (p : Fin H → ℕ) (x : Alg odd H) :
    intoConverted odd u T' (iterD odd p x) = iterD _ (newOrder u p) (intoConverted odd u T' x) := by
  induction p using orders_induction with
  | zero => rw [newOrder_zero, iterD_zero, iterD_zero]
  | step p a ih => rw [iterD_step, intoConverted_derivative, ih, newOrder_step, iterD_step]

theorem reflect_intoConverted (x : Alg odd H) : reflectFields _ H' (intoConverted odd u T' x) =
    intoConverted odd u T' (reflectFields odd H x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [intoConverted_jet, reflect_jet, reflect_jet, map_smul, intoConverted_jet]
    rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {odd} in
/-- The images have the same parity. -/
theorem Homogeneous.intoConverted {k : ℕ} {x : Alg odd H} (hx : Homogeneous odd k x) :
    Homogeneous (cotangentOdd H' T' odd) k (intoConverted odd u T' x) := by
  rw [Homogeneous, reflect_intoConverted, hx, map_smul]

/-- The images contain no momenta. -/
theorem intoConverted_base (x : Alg odd H) : intoConverted odd u T' x ∈ baseJets H' T' odd := by
  induction x using Operator.induction with
  | c z =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ z
  | j i p =>
    rw [intoConverted_jet]
    exact baseJets_jet i _
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- Different operators have different images. A left inverse puts the momenta to zero and forgets
the derivatives in the additional directions. -/
theorem intoConverted_injective : Function.Injective (intoConverted (H := H) odd u T') := by
  let f (i : ι ⊕ ι) (q : Fin H' → ℕ) : Alg odd H := Sum.elim (fun i => jet odd i (q ∘ u)) 0 i
  let r : Alg (cotangentOdd H' T' odd) H' →ₐ[ℂ] Alg odd H :=
    Operator.lift _ f fun i j p q => by
      rcases i with i | i
      · rcases j with j | j
        · exact commute odd i j _ _
        · exact (mul_zero _).trans (by rw [show f (.inr j) q = 0 from rfl, zero_mul, smul_zero])
      · exact (zero_mul _).trans (by rw [show f (.inr i) p = 0 from rfl, mul_zero, smul_zero])
  refine Function.LeftInverse.injective (g := r) fun x => ?_
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [intoConverted_jet, show r (jet _ (.inl i) _) = _ from lift_jet _ _ _ _ _]
    exact congrArg (jet odd i) (funext (newOrder_apply u p))
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem intoConverted_product {n : ℕ} (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
    intoConverted odd u T' (product odd a p) =
      product (cotangentOdd H' T' odd) (Sum.inl ∘ a) (newOrder u ∘ p) := by
  rw [product, map_orderedProduct]
  simp only [intoConverted_jet]
  rfl

/-- The variational derivatives of the images are the images of the variational derivatives. -/
theorem euler_intoConverted (i : ι) (x : Alg odd H) :
    euler (cotangentOdd H' T' odd) (.inl i) (intoConverted odd u T' x) =
      intoConverted odd u T' (euler odd i x) := by
  induction mem_wordSpan odd x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, a, p, -, rfl⟩ := hx
    rw [intoConverted_product]
    cases n with
    | zero =>
      have h1 {ν : Type} (o : ν → Bool) {K : ℕ} (a : Fin 0 → ν) (p : Fin 0 → Fin K → ℕ) :
        product o a p = algebraMap ℂ _ 1 := (map_one _).symm
      rw [h1, h1, euler_scalar, euler_scalar, map_zero]
    | succ n =>
      rw [euler_word, euler_word, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, Sum.inl.injEq, newOrder_sum]
      split_ifs
      · rw [map_smul, intoConverted_iterD, intoConverted_product]
        rfl
      · exact (map_zero _).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

variable {odd}

/-- The variational derivative in a momentum of the product of a momentum and an operator without
momenta. -/
theorem euler_momentum_mul {x : Alg (cotangentOdd H T odd) H} (hx : x ∈ baseJets H T odd)
    (c a : ι) : euler (cotangentOdd H T odd) (.inr a) (jet _ (.inr c) 0 * x) =
      if c = a then x else 0 := by
  have h (p : Fin H → ℕ) : partialJet (cotangentOdd H T odd) (.inr a) p
      (jet (cotangentOdd H T odd) (.inr c) 0 * x) = if c = a ∧ 0 = p then x else 0 := by
    rw [partialJet_mul, partialJet_base a p hx, mul_zero, add_zero, partialJet_jet]
    simp only [Sum.inr.injEq, ite_mul, one_mul, zero_mul]
  rw [euler_partial _ _ _ fun p h0 => (h p).trans (ite_eq_right fun h' => h0 h'.2.symm), h]
  simp only [and_true]

end Operators

namespace PairingData

/-! ### Evolutionary vector fields -/

section Evolution

variable {ν : Type} {H T k : ℕ} (C : PairingData ν H T) {V Q : ν → Alg C.odd H}

/-- An evolutionary vector field acts on the interactions. -/
theorem evolution_class (hV : ∀ i, Homogeneous C.odd ((C.odd i).toNat + k) (V i)) {x : Alg C.odd H}
    (hx : C.localClass x = 0) : C.localClass (C.evolution V hV x) = 0 :=
  C.localClass_detect (C.localClass ∘ₗ C.evolution V hV) (fun a y => by
    rw [LinearMap.comp_apply, ← iterD_single, C.evolution_iterD, iterD_single,
      C.localClass_derivative]) (by
    rw [LinearMap.comp_apply, ← map_one (algebraMap ℂ (Alg C.odd H)), C.evolution_scalar,
      map_zero]) hx

/-- A total derivative is an evolutionary vector field. Its characteristics are the derivatives of
the fields. -/
theorem evolution_total (z : Fin H)
    (hV : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 0) ((derivatives _ H).D z (jet C.odd i 0)))
    (x : Alg C.odd H) : C.evolution (fun i => (derivatives _ H).D z (jet C.odd i 0)) hV x =
      (derivatives _ H).D z x := by
  induction x using Operator.induction with
  | c z => rw [evolution_scalar, derivative_scalar]
  | j i p => rw [evolution_jet, step, step, iterD_jet, zero_add, add_comm]
  | mul x y hx hy => rw [evolution_mul, hx, hy, twist_zero, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The commutator** of an even and an odd evolutionary vector field is the evolutionary vector
field whose characteristics are its values on the fields. -/
theorem evolution_commutator (hV : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 0) (V i))
    (hQ : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 1) (Q i))
    (hW : ∀ i, Homogeneous C.odd ((C.odd i).toNat + 1)
      (C.evolution V hV (Q i) - C.evolution Q hQ (V i))) (x : Alg C.odd H) :
    C.evolution V hV (C.evolution Q hQ x) - C.evolution Q hQ (C.evolution V hV x) =
      C.evolution (fun i => C.evolution V hV (Q i) - C.evolution Q hQ (V i)) hW x := by
  induction x using Operator.induction with
  | c z => simp only [evolution_scalar, map_zero, sub_zero]
  | j i p => simp only [evolution_jet, evolution_iterD, map_sub]
  | mul x y hx hy =>
    have h1 : C.evolution V hV (twist _ 1 x) = twist _ 1 (C.evolution V hV x) := by
      rw [twist_odd _ odd_one, twist_odd _ odd_one]
      exact ((reflect_derivation _ _ _ _ x).trans (by rw [pow_zero, one_smul]; rfl)).symm
    simp only [evolution_mul, map_add, twist_zero, h1, ← hx, ← hy]
    noncomm_ring
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, ← hx, ← hy]
    abel

end Evolution

/-! ### The BRST variation generated by a density -/

section Charge

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T)

/-- The sign from the exchange of the variational derivatives of a density in two paired fields. -/
theorem pair_exchange (hd : 0 < H + T) (hG : G.fields.Compatible) (i j : ι) : G.pair i j *
    (-1) ^ ((H + T + (G.odd i).toNat) * (H + T + (G.odd j).toNat)) = G.pair j i := by
  have hc : G.pair j i = (-1 : ℂ) ^ (H + T) * exchange G.odd i j * G.pair i j := hG i j
  by_cases h0 : G.pair i j = 0
  · rw [hc, h0, zero_mul, mul_zero]
  have hp := G.parity i j h0
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  rw [hd', Nat.add_sub_cancel] at hp
  have h1 : (d + 1 + (G.odd i).toNat) * (d + 1 + (G.odd j).toNat) = d * (d + 1) + (d + 1) +
      ((G.odd i).toNat + (G.odd j).toNat) * (d + 1) + (G.odd i).toNat * (G.odd j).toNat := by ring
  rw [hc, exchange_eq, hd', h1, pow_add, pow_add, pow_add, pow_mul _ (_ + _), hp, ← pow_mul,
    (Nat.even_mul_succ_self d).neg_one_pow]
  ring

variable [Fintype ι]

/-- **The BRST variation** `𝒬 φ^j = ∑_i ⟨φ^i, φ^j⟩ E_i F` of the field `φ^j`, generated by the
density `F`. Here `E_i` is the variational derivative. For the bulk `ℂ^(h+r) × ℝ^(t+s)` of a defect
this is `Defect.Intrinsic.fieldVariation`, by definition. -/
def fieldCharge (F : Alg G.odd H) (j : ι) : Alg G.odd H := ∑ i, G.pair i j • euler G.odd i F

theorem fieldCharge_parity (hd : 0 < H + T) {F : Alg G.odd H} (hF : Homogeneous G.odd (H + T) F)
    (j : ι) : Homogeneous G.odd ((G.odd j).toNat + 1) (G.fieldCharge F j) := by
  refine Homogeneous.sum _ fun i _ => ?_
  by_cases h0 : G.pair i j = 0
  · rw [h0, zero_smul]
    exact Homogeneous.zero
  · refine ((hF.euler i).congr ?_).smul _
    have hp := G.parity i j h0
    obtain ⟨d, hd⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel] at hp
    rw [hd, pow_add, pow_succ, ← hp]
    cases G.odd i <;> cases G.odd j <;> norm_num

/-- The sum `∑ 𝒬 φ^j E_j F` is `𝒬 F` up to total derivatives, and its class is the classical bracket
of `F` with itself. -/
theorem localClass_fieldCharge (F : Alg G.odd H) :
    G.localClass (∑ j, G.fieldCharge F j * euler G.odd j F) = G.selfBracket F := by
  simp only [fieldCharge, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  exact Finset.sum_comm

section Variation

variable (hd : 0 < H + T) (hG : G.fields.Compatible) {F : Alg G.odd H}
  (hF : Homogeneous G.odd (H + T) F) (h : G.selfBracket F = 0) {V : ι → Alg G.odd H}
  (hV : ∀ i, Homogeneous G.odd ((G.odd i).toNat + 0) (V i))

include hd hG hF h

/-- Let `F` solve the classical master equation, and let `δ` be an even evolutionary vector field.
Then `∑ δ(𝒬 φ^i) E_i F` is a total derivative, up to a constant. For this is one half of the
variation of `∑ 𝒬 φ^i E_i F`, because the pairing is symmetric. -/
theorem sum_variation_charge :
    ∑ i, G.localClass (G.evolution V hV (G.fieldCharge F i) * euler G.odd i F) = 0 := by
  let E (i : ι) := euler G.odd i F
  have h1 (k i : ι) : G.pair k i • G.localClass (E k * G.evolution V hV (E i)) =
      G.pair i k • G.localClass (G.evolution V hV (E i) * E k) := by
    have h2 : Homogeneous G.odd (H + T + (G.odd i).toNat + 0) (G.evolution V hV (E i)) :=
      derivation_homogeneous G.odd 0 _ (fun i p => (hV i).iterD p) (hF.euler i)
    rw [homogeneous_commute (hF.euler k) h2, map_smul, smul_smul, add_zero, G.pair_exchange hd hG]
  have h2 : ∑ i, G.localClass (G.fieldCharge F i * G.evolution V hV (E i)) =
      ∑ i, G.localClass (G.evolution V hV (G.fieldCharge F i) * E i) := by
    simp only [fieldCharge, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => h1 k i, Finset.sum_comm]
  have h3 := G.evolution_class hV ((G.localClass_fieldCharge F).trans h)
  simp only [map_sum, evolution_mul, twist_zero, map_add, Finset.sum_add_distrib] at h3
  rw [h2, ← two_smul ℂ] at h3
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

include hV in
/-- Let `F` solve the classical master equation. For operators `V^i` with the parities of the fields
`∑ ± V^i 𝒬 E_i F` is a total derivative, up to a constant. The proof compares the two orders of the
charge and of the vector field `δ φ^i = V^i` on `F`. -/
theorem sum_variation_euler : ∑ i, (-1 : ℂ) ^ (G.odd i).toNat • G.localClass (V i *
    G.evolution (G.fieldCharge F) (G.fieldCharge_parity hd hF) (euler G.odd i F)) = 0 := by
  let hQ := G.fieldCharge_parity hd hF
  have hW (i : ι) : Homogeneous G.odd ((G.odd i).toNat + 1)
      (G.evolution V hV (G.fieldCharge F i) - G.evolution (G.fieldCharge F) hQ (V i)) := by
    have h1 : Homogeneous G.odd ((G.odd i).toNat + 1 + 0) (G.evolution V hV (G.fieldCharge F i)) :=
      derivation_homogeneous G.odd 0 _ (fun i p => (hV i).iterD p) (hQ i)
    have h2 : Homogeneous G.odd ((G.odd i).toNat + 0 + 1)
        (G.evolution (G.fieldCharge F) hQ (V i)) :=
      derivation_homogeneous G.odd 1 _ (fun i p => (hQ i).iterD p) (hV i)
    rw [sub_eq_add_neg, ← neg_one_smul ℂ]
    exact h1.add (h2.smul _)
  -- the charge of `δ F`, which is `∑ V^i E_i F` up to a total derivative
  have h1 : G.localClass (G.evolution V hV F - ∑ i, V i * euler G.odd i F) = 0 := by
    rw [map_sub, G.localClass_vary, map_sum, sub_self]
  have h2 := G.evolution_class hQ h1
  have h3 (i : ι) : twist G.odd 1 (V i) = (-1 : ℂ) ^ (G.odd i).toNat • V i := by
    rw [twist_homogeneous 1 (hV i), one_mul, add_zero]
  simp only [map_sub, map_sum, evolution_mul, map_add, h3, smul_mul_assoc, map_smul,
    Finset.sum_add_distrib] at h2
  -- the variation of `𝒬 F`
  have h4 : G.localClass (G.evolution V hV (G.evolution (G.fieldCharge F) hQ F)) = 0 := by
    refine G.evolution_class hV ((G.localClass_vary _ hQ F).trans ?_)
    rw [← map_sum, G.localClass_fieldCharge, h]
  -- the commutator
  have h5 := congrArg G.localClass (G.evolution_commutator hV hQ hW F)
  rw [G.localClass_vary _ hW, map_sub, h4] at h5
  simp only [sub_mul, map_sub, Finset.sum_sub_distrib, G.sum_variation_charge hd hG hF h hV] at h5
  rw [zero_sub, zero_sub, neg_inj] at h5
  rwa [h5, sub_add_cancel_left, neg_eq_zero] at h2

end Variation

/-- An odd vector field on the fields `X^j` and the momenta. If its values on the fields `X^j` are
the images of `Q^j`, it maps the image of an operator to the image of its variation under
`φ^j ↦ Q^j`. -/
theorem derivation_intoConverted {ι : Type} {H T H' T' : ℕ} (G : PairingData ι H T)
    (u : Fin H ↪ Fin H') {Q : ι → Alg G.odd H}
    (hQ : ∀ j, Homogeneous G.odd ((G.odd j).toNat + 1) (Q j))
    {V : ι ⊕ ι → Alg (cotangentOdd H' T' G.odd) H'}
    (hV : ∀ i p, Homogeneous (cotangentOdd H' T' G.odd)
      ((cotangentOdd H' T' G.odd i).toNat + 1) (iterD _ p (V i)))
    (h : ∀ j, V (.inl j) = intoConverted G.odd u T' (Q j)) (x : Alg G.odd H) :
    derivation (cotangentOdd H' T' G.odd) 1 (fun i p => iterD _ p (V i)) hV
      (intoConverted G.odd u T' x) = intoConverted G.odd u T' (G.evolution Q hQ x) := by
  induction x using Operator.induction with
  | c z => rw [AlgHom.commutes, derivation_scalar, evolution_scalar, map_zero]
  | j i p => rw [intoConverted_jet, derivation_jet, h, evolution_jet, intoConverted_iterD]
  | mul x y hx hy =>
    rw [map_mul, derivation_mul, hx, hy, evolution_mul, map_add, map_mul, map_mul,
      twist_odd _ odd_one, twist_odd _ odd_one, reflect_intoConverted]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The variational derivatives of a solution of the classical master equation are BRST closed.**
The proof adds a letter `ε^i` for each field `φ^i`, of the same parity and without pairings, and
applies `sum_variation_euler` to `δ φ^i = ε^i`. -/
theorem charge_euler (hd : 0 < H + T) (hG : G.fields.Compatible) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + T) F) (h : G.selfBracket F = 0) (i : ι) :
    G.evolution (G.fieldCharge F) (G.fieldCharge_parity hd hF) (euler G.odd i F) = 0 := by
  let o := cotangentOdd H (H + 1) G.odd
  let C : PairingData (ι ⊕ ι) H T := {
    odd := o
    pair := fun i j => match i, j with
      | .inl i, .inl j => G.pair i j
      | _, _ => 0
    parity := fun i j => by
      rcases i with i | i <;> rcases j with j | j
      · exact G.parity i j
      all_goals exact fun h => absurd rfl h }
  let I := intoConverted G.odd (Function.Embedding.refl (Fin H)) (H + 1)
  have hC : C.fields.Compatible := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hG i j
    all_goals exact (mul_zero _).symm
  have hI {x : Alg G.odd H} (hx : G.localClass x = 0) : C.localClass (I x) = 0 :=
    map_class (G := G) (G' := C) I (fun a x => intoConverted_derivative _ _ _ a x) hx
  have hE (e : ι) : euler o (.inl e) (I F) = I (euler G.odd e F) := euler_intoConverted _ _ _ e F
  have hF' : Homogeneous o (H + T) (I F) := hF.intoConverted _ _
  have h2 (j : ι) : C.fieldCharge (I F) (.inl j) = I (G.fieldCharge F j) := by
    rw [fieldCharge, Fintype.sum_sum_type]
    change ∑ i, G.pair i j • euler o (.inl i) (I F) + ∑ i : ι, (0 : ℂ) • _ = _
    simp only [hE, zero_smul, Finset.sum_const_zero, add_zero, fieldCharge, map_sum, map_smul]
  -- the classical master equation with the additional letters
  have hs : C.selfBracket (I F) = 0 := by
    rw [← C.localClass_fieldCharge, Fintype.sum_sum_type]
    refine (congrArg _ ?_).trans (hI ((G.localClass_fieldCharge F).trans h))
    rw [map_sum]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_eq_zero fun a _ => ?_)).trans (add_zero _)
    · rw [h2, map_mul]
      exact congrArg _ (hE j)
    · exact (congrArg _ (euler_base (intoConverted_base _ _ _ F) a)).trans (mul_zero _)
  -- the variation of the fields by the additional letters
  let V : ι ⊕ ι → Alg o H := Sum.elim (fun i => jet o (.inr i) 0) fun _ => 0
  have hV (i : ι ⊕ ι) : Homogeneous o ((o i).toNat + 0) (V i) := by
    rcases i with i | i
    · have h1 : o (.inr i) = o (.inl i) := by
        change (G.odd i ^^ decide (Odd (H + (H + 1) - 1))) = G.odd i
        rw [decide_eq_false (Nat.not_odd_iff_even.mpr ⟨H, by omega⟩), Bool.xor_false]
      rw [← h1]
      exact homogeneous_jet o (.inr i) 0
    · exact Homogeneous.zero
  let y (i : ι) := G.evolution (G.fieldCharge F) (G.fieldCharge_parity hd hF) (euler G.odd i F)
  have h3 (e : ι) : C.evolution (C.fieldCharge (I F)) (C.fieldCharge_parity hd hF')
      (euler o (.inl e) (I F)) = I (y e) := by
    rw [hE]
    exact G.derivation_intoConverted _ _ _ h2 _
  have h4 : C.localClass (∑ i, (-1 : ℂ) ^ (G.odd i).toNat • (jet o (.inr i) 0 * I (y i))) = 0 := by
    refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans
      ((add_zero _).symm.trans ((congrArg (_ + ·) (Finset.sum_eq_zero fun a _ => ?_).symm).trans
        ((Fintype.sum_sum_type _).symm.trans (C.sum_variation_euler hd hC hF' hs hV)))))
    · rw [map_smul, ← h3]
      rfl
    · exact (congrArg _ ((congrArg C.localClass (zero_mul _)).trans (map_zero _))).trans
        (smul_zero _)
  -- the variational derivative in `ε^i`
  have h5 (j : ι) : euler o (.inr i) ((-1 : ℂ) ^ (G.odd j).toNat • (jet o (.inr j) 0 * I (y j))) =
      if j = i then (-1 : ℂ) ^ (G.odd j).toNat • I (y j) else 0 := by
    rw [map_smul, euler_momentum_mul (intoConverted_base _ _ _ _), smul_ite, smul_zero]
  have h6 := (Finset.sum_congr rfl fun j _ => h5 j).symm.trans
    ((map_sum _ _ _).symm.trans (C.euler_class (.inr i) h4))
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] at h6
  exact (map_eq_zero_iff I (intoConverted_injective _ _ _)).mp
    ((smul_eq_zero.mp h6).resolve_left (pow_ne_zero _ (by norm_num)))

/-- **The BRST operator squares to zero on the fields** if `F` solves the classical master
equation. -/
theorem fieldCharge_square (hd : 0 < H + T) (hG : G.fields.Compatible) {F : Alg G.odd H}
    (hF : Homogeneous G.odd (H + T) F) (h : G.selfBracket F = 0) (j : ι) :
    G.evolution (G.fieldCharge F) (G.fieldCharge_parity hd hF) (G.fieldCharge F j) = 0 := by
  conv_lhs => rw [show G.fieldCharge F j = ∑ i, G.pair i j • euler G.odd i F from rfl]
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, G.charge_euler hd hG hF h, smul_zero]

end Charge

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
  Q j := intoConverted G.odd u T' (G.fieldCharge F j)
  W := κ • kineticTerm K z T'
  baseQ _ := intoConverted_base _ u T' _
  baseW := Subalgebra.smul_mem _ (kineticTerm_base K z) _
  parityQ j := (G.fieldCharge_parity (by omega) hF j).intoConverted u T'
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
      intoConverted G.odd u T' (G.fieldCharge F a) :=
    (congrArg (_ + ·) (zero_smul _ _)).trans (add_zero _)
  rw [C.localClass_vary, Fintype.sum_sum_type, h4]
  simp only [h2, h3, mul_zero, map_zero, Finset.sum_const_zero, add_zero, dzPart, Sum.elim_inl,
    fieldCharge, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_comm

/-- The charge of the converted theory on the image of an operator is the image of its BRST
variation. -/
theorem converted_charge_apply (κ : ℂ) (x : Alg G.odd H) :
    (converted K u z hd hF κ).charge (intoConverted G.odd u T' x) = intoConverted G.odd u T'
      (G.evolution (G.fieldCharge F) (G.fieldCharge_parity (by omega) hF) x) :=
  G.derivation_intoConverted u _ _ (fun _ => rfl) x

/-- `𝒬² = 0` on the fields of the converted theory, if this holds in the old theory. It holds there
if `F` solves the classical master equation (`fieldCharge_square`). -/
theorem converted_charge (hQ : ∀ j, G.evolution (G.fieldCharge F)
    (G.fieldCharge_parity (by omega) hF) (G.fieldCharge F j) = 0) (κ : ℂ) (j : ι) :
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

module

public import HTProof.Examples.LoopValue
public import HTProof.Analysis.Polarization
public import Mathlib.Algebra.Lie.CartanCriterion

/-!
# The exact condition for gauge theories without topological directions

Layer D, statement D6 of `SPEC.md`. Let `T = 0` and `H ≥ 1`. As in `HolomorphicGauge.lean` let `L`
be a finite-dimensional complex Lie algebra with basis `b_a`, `V` a finite-dimensional
representation, and

  `F = ½ b[c, c] + b[c, X] + W`   (`GaugeTheory.density`)

with a density `W` in the jets of the ghosts `c` and the matter fields `X`. The density `F`
defines a theory if and only if

* `𝒬 W` is a total derivative, up to a constant, and
* `Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))` for all `x ∈ L`

(`holomorphicGauge_exact`). The first condition is the classical master equation. The second one is
the cancellation of the anomaly at one loop, and there is no further condition. This is about the
density `F` itself: corrections of `F` of order `ħ` are not considered. The anomaly is
(`HolomorphicGauge.loopClass_det`)

  `Z = ε ∑_a (Tr_L - Tr_V)(b_{a_0} ⋯ b_{a_H}) [D(c^{a_0}, …, c^{a_H})]`,
  `D(c_0, …, c_H) = ∑_π sign(π) ∂_{π(0)} c_0 ⋯ ∂_{π(H-1)} c_{H-1} c_H`   (`gradientDet`),

where `ε = -1` if `4` divides `H` and `ε = 1` if not. In eta it stands with `ħ r^(H+1) / (H+1)!`
(`holomorphicGauge_eta`). With the sign `χ` of `SPEC.md` one has `(-1)^(H+1)` in place of `ε`. (This
is a computation by hand.)

For `W = 0` the second condition is the vanishing of the anomaly in Proposition 3.9 of Williams
(arXiv:2404.16128). For the other sources see `HolomorphicGauge.lean`.

**Parities.** In this density the ghosts `c` are odd, and all matter fields `X` are even, that is,
bosonic. A loop of even fields has the sign opposite to that of a loop of ghosts
(`HolomorphicGauge.loop_value`), and this gives the difference of the two traces. Fermionic matter
is not covered here. Its loops have the same sign as those of the ghosts, so its trace would enter
with the opposite sign. This is formalized only for one-dimensional `L` (`abelian_iff`).

**Special cases.**

* `H = 1`: the trace form of `V` is the Killing form of `L` (`gaugedBetaGamma_iff`, and
  `gaugedBetaGamma` for `W = 0`). This is the case for `V = L` (`gaugedBetaGamma_adjoint`).
* `H = 2` is the holomorphic twist of four-dimensional `N=1` gauge theory. For an invariant
  superpotential `W = w(X)` it exists if and only if the cubic anomaly cancels,
  `Tr_V(x³) = Tr_L((ad x)³)` (`holomorphicGauge_superpotential_iff`, for every even `H`;
  `holomorphicGauge_cubic`). If `L` has a nondegenerate invariant bilinear form, for instance for
  reductive `L`, the condition is `Tr_V(x³) = 0` (`holomorphicGauge_chiral_iff`). The twist is not
  formalized.
* For `H` even the condition holds if `L` and `V` have nondegenerate invariant bilinear forms
  (`holomorphicGauge_selfdual`), for instance for semisimple `L` and `V = 0` (`superYangMills`). For
  `H = 2` this applies to pure super Yang–Mills theory, to SQCD, where `V = R ⊕ R*`, to `N=2`
  theories, where `V` is the sum of `L` and some `R ⊕ R*`, and to `N=4` theories, where `V` is the
  sum of three copies of `L`. Of these only the first is written out in Lean.
* The condition holds if `Tr_V(x_0 ⋯ x_H) - Tr_L(ad x_0 ⋯ ad x_H)` changes its sign when the order
  of the `x_k` is reversed (`HolomorphicGauge.trace_of_reversal`, `holomorphicGauge`). For `H ≤ 2`
  the two are equivalent. For `H = 3` they are not: with `L = sl_2` and `V` the sum of 16 copies of
  `ℂ²` the traces of `x⁴` are equal (this is `SU(2)` with `N_f = 8` in Costello, arXiv:2302.00770,
  section 4.1), but the difference does not change its sign. (This is a computation by hand.)

In the proof `Z` is a sum over `H!` closed loops through `H+1` words. They all have the same value
(`HolomorphicGauge.chain_value`). A sum of the classes of the operators `D` vanishes if and only if
the symmetrization of the coefficients does (`PairingData.sum_gradientDet_eq_zero_iff`). By
polarization the symmetrized traces of products agree if and only if the traces of powers do
(`HolomorphicGauge.symmetrized_iff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples

open Operator Koszul TensorProduct GaugeTheory
open Abelian (Joined)
open scoped Classical

namespace HolomorphicGauge

section Traces

variable {L : Type*} (V : Type*) [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [LieRingModule L V] [LieModule ℂ L V]

/-- The difference `Tr_V(x_1 ⋯ x_n) - Tr_L(ad x_1 ⋯ ad x_n)`. -/
def traceDifference {n : ℕ} (x : Fin n → L) : ℂ :=
  LinearMap.trace ℂ V (List.ofFn fun k => LieModule.toEnd ℂ L V (x k)).prod -
    LinearMap.trace ℂ L (List.ofFn fun k => LieAlgebra.ad ℂ L (x k)).prod

/-- The same as a multilinear form. -/
def traceDifferenceForm (n : ℕ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => L) ℂ :=
  (LinearMap.trace ℂ V).compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℂ n
    (Module.End ℂ V)).compLinearMap fun _ => (LieModule.toEnd ℂ L V : L →ₗ[ℂ] Module.End ℂ V)) -
  (LinearMap.trace ℂ L).compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℂ n
    (Module.End ℂ L)).compLinearMap fun _ => (LieAlgebra.ad ℂ L : L →ₗ[ℂ] Module.End ℂ L))

theorem traceDifferenceForm_apply {n : ℕ} (x : Fin n → L) :
    traceDifferenceForm V n x = traceDifference V x := rfl

theorem traceDifference_diagonal (n : ℕ) (x : L) : traceDifference V (fun _ : Fin n => x) =
    LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ n) -
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ n) := by
  simp [traceDifference]

variable {α : Type} (b : Module.Basis α ℂ L)

/-- **Polarization of the traces.** The symmetrized traces of the products of basis elements of `L`
on `V` and on `L` are equal if and only if the traces of the powers of all elements are equal. -/
theorem symmetrized_iff (n : ℕ) :
    (∀ a : Fin n → α, ∑ π : Equiv.Perm (Fin n), traceDifference V (b ∘ a ∘ π) = 0) ↔
      ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ n) =
        LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ n) := by
  have h1 : (∀ a : Fin n → α, ∑ π : Equiv.Perm (Fin n), traceDifference V (b ∘ a ∘ π) = 0) ↔
      ∀ x : Fin n → L, ∑ π : Equiv.Perm (Fin n), traceDifferenceForm V n (x ∘ π) = 0 := by
    refine ⟨fun h x => ?_, fun h a => h (b ∘ a)⟩
    have hs : ∑ π : Equiv.Perm (Fin n), (traceDifferenceForm V n).domDomCongr π = 0 :=
      Module.Basis.ext_multilinear (fun _ => b) fun a => by
        rw [sum_apply]
        exact h a
    have := congrArg (fun f => f x) hs
    rwa [sum_apply] at this
  rw [h1, ← multilinear_diagonal_iff]
  refine forall_congr' fun x => ?_
  rw [traceDifferenceForm_apply, traceDifference_diagonal, sub_eq_zero]

variable {V} in
/-- The hypothesis of `holomorphicGauge` implies the exact condition: take all `x_k` equal. -/
theorem trace_of_reversal {n : ℕ}
    (hD : ∀ x : Fin n → L, traceDifference V x + traceDifference V (x ∘ Fin.rev) = 0) (x : L) :
    LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ n) =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ n) := by
  have h : traceDifference V (fun _ : Fin n => x) + traceDifference V (fun _ : Fin n => x) = 0 :=
    hD fun _ => x
  rw [← two_mul, traceDifference_diagonal] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)

variable (L) in
/-- For `H = 1` the condition says that the trace form of `V` is the Killing form of `L`. -/
theorem traceForm_eq_iff : LieModule.traceForm ℂ L V = killingForm ℂ L ↔
    ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ 2) =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ 2) := by
  rw [killingForm, LinearMap.BilinForm.ext_iff_of_isSymm ⟨LieModule.traceForm_comm ℂ L V⟩
    ⟨LieModule.traceForm_comm ℂ L L⟩]
  refine forall_congr' fun x => ?_
  rw [LieModule.traceForm_apply_apply, LieModule.traceForm_apply_apply, sq, sq]
  rfl

end Traces

section Loops

variable {H : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- The class `[∑_π sign(π) ∂_{π(0)} c^{a_0} ⋯ ∂_{π(H-1)} c^{a_{H-1}} c^{a_H}]` of ghosts. -/
def ghostDet (a : Fin (H + 1) → α) : In (free H α β).odd H :=
  (free H α β).localClass (gradientDet _ fun v => .inl (.inl (a v)))

omit [Fintype α] [Fintype β] in
theorem ghostDet_symmetric (a : Fin (H + 1) → α) (τ : Equiv.Perm (Fin (H + 1))) :
    (ghostDet (a ∘ τ) : In (free H α β).odd H) = ghostDet a :=
  (free H α β).gradientDet_symmetric (c := fun v => .inl (.inl (a v))) (fun _ => rfl) τ

/-- **Every closed loop has the same value.** Along a matching `p` which is a closed loop, the loop
of the ghosts and the loop of the matter fields add up to
`(ε / H!) ∑_a (Tr_L - Tr_V)(b_{a_0} ⋯ b_{a_H}) [D(c^{a_0}, …, c^{a_H})]`. -/
theorem chain_value (hH : 0 < H) {p : Pairings H H} (hj : Joined p) (hc : p.val.card = H + 1)
    (hL : (graph p).Laman H 0) :
    (chain .inl (adjoint b) p + chain .inr (action b e) p : In (free H α β).odd H) =
      (anomalySign H * (H.factorial : ℂ)⁻¹) • ∑ a : Fin (H + 1) → α,
        (-traceDifference V (b ∘ a)) • ghostDet a := by
  have hg : (graph p).Connected := hL.connected hH (by omega)
  obtain ⟨σ, J, hJ⟩ := hj.exists_perm hc
  have hσ := loop_cycle hJ hg
  obtain ⟨τ, hτ⟩ := circuit_cycle hH hσ
  have hv (a : Fin (H + 1) → α) : (ghostLoop p σ a : In (free H α β).odd H) =
      (anomalySign H * (H.factorial : ℂ)⁻¹) • ghostDet a := by
    refine (loop_value (G := free H α β) (cotangent_compatible _ _ _) hH (b := .inr (.inl (a 0)))
      (f := .inl (.inl (a 0))) (ite_eq_left rfl) (c := fun v => .inl (.inl (a v))) (fun _ => rfl)
        hJ hσ).trans ?_
    rw [show (free H α β).odd (.inl (.inl (a 0))) = true from rfl, ite_eq_left rfl, one_mul]
    rfl
  rw [chain_joined hJ hH hj hc hg Sum.inl_injective (s := true) (fun _ => rfl),
    chain_joined hJ hH hj hc hg Sum.inr_injective (s := false) (fun _ => rfl),
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl α)) _ _ fun a => ?_
  change _ = _ • (-traceDifference V (b ∘ a ∘ τ)) • ghostDet (a ∘ τ)
  have h : traceDifference V (b ∘ a ∘ τ) = circuit (fun v => action b e (a v)) σ -
      circuit (fun v => adjoint b (a v)) σ := by
    rw [(hτ _).1, (hτ _).1, traceDifference, ← trace_matrix b, ← trace_matrix e]
    rfl
  rw [hv, h, ghostDet_symmetric, ← add_smul, smul_smul, smul_smul, ite_eq_left rfl,
    ite_eq_right (by decide)]
  congr 1
  ring

/-- **The anomaly at one loop.** The class of the terms with one loop is

  `Z = ε ∑_a (Tr_L - Tr_V)(b_{a_0} ⋯ b_{a_H}) [D(c^{a_0}, …, c^{a_H})]`,

where `D(c_0, …, c_H) = ∑_π sign(π) ∂_{π(0)} c_0 ⋯ ∂_{π(H-1)} c_{H-1} c_H`, and `ε = -1` if `4`
divides `H`, `ε = 1` if not. -/
theorem loopClass_det (hH : 0 < H) : loopClass H b e =
    anomalySign H • ∑ a : Fin (H + 1) → α, (-traceDifference V (b ∘ a)) • ghostDet a := by
  let F (p : Pairings H H) : In (free H α β).odd H :=
    chain .inl (adjoint b) p + chain .inr (action b e) p
  have h0 (p : Pairings H H) (hp : F p ≠ 0) : (graph p).Laman H 0 := by
    by_contra hL
    have h := term_off_laman (free H α β) hL
    exact hp (by simp only [F, chain, h, smul_zero, Finset.sum_const_zero, add_zero])
  have h1 : ∀ p ∈ Finset.univ.filter fun p : Pairings H H =>
      (p.val.card = H + 1 ∧ Joined p) ∧ (graph p).Laman H 0, F p = _ := fun p hp =>
    chain_value b e hH (Finset.mem_filter.mp hp).2.1.2 (Finset.mem_filter.mp hp).2.1.1
      (Finset.mem_filter.mp hp).2.2
  rw [loopClass_eq b e hH, ← Finset.sum_filter_of_ne (p := fun p => (graph p).Laman H 0)
    fun p _ => h0 p, Finset.filter_filter, Finset.sum_congr rfl h1, Finset.sum_const, card_loops hH,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr H.factorial_ne_zero), mul_one]

/-- The terms with one loop cancel if and only if `Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))` for all
`x ∈ L`. -/
theorem loopClass_eq_zero_iff (hH : 0 < H) : loopClass H b e = 0 ↔
    ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ (H + 1)) =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ (H + 1)) := by
  rw [loopClass_det b e hH, smul_eq_zero_iff_right (anomalySign_ne_zero H), ← symmetrized_iff V b]
  refine ((free H α β).sum_gradientDet_eq_zero_iff (g := fun a => .inl (.inl a))
    (Sum.inl_injective.comp Sum.inl_injective) (fun _ => rfl)
      fun a => -traceDifference V (b ∘ a)).trans (forall_congr' fun a => ?_)
  rw [Finset.sum_neg_distrib, neg_eq_zero]

end Loops

end HolomorphicGauge

open HolomorphicGauge

variable {H : ℕ} {α β : Type} [Fintype α] [Fintype β] {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (b : Module.Basis α ℂ L)
  (e : Module.Basis β ℂ V)

/-- **Gauge theories without topological directions, exactly.** Let `H ≥ 1`, and let `W` be a
density in the jets of the ghosts and of the matter fields. The density `½ b[c, c] + b[c, X] + W`
defines a theory if and only if `𝒬 W` is a total derivative, up to a constant, and
`Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))` for all `x ∈ L`. The matter `X` in `V` is bosonic. -/
theorem holomorphicGauge_exact (hH : 0 < H) {W : Alg (cotangentOdd H 0 (parity α β)) H}
    (hW : W ∈ baseJets H 0 (parity α β)) (hp : Homogeneous _ (H + 0) W) :
    (cotangent H 0 (parity α β)).Consistent (density b e W) ↔
      (cotangent H 0 (parity α β)).localClass (charge b e W) = 0 ∧
        ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ (H + 1)) =
          LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ (H + 1)) :=
  (holomorphicGauge_iff b e hH hW hp).trans
    (and_congr_right fun _ => loopClass_eq_zero_iff b e hH)

/-- The case `W = 0`: the density `½ b[c, c] + b[c, X]` defines a theory if and only if
`Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))` for all `x ∈ L`. -/
theorem holomorphicGauge_matter_iff (hH : 0 < H) :
    (cotangent H 0 (parity α β)).Consistent (density b e 0) ↔
      ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ (H + 1)) =
        LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ (H + 1)) := by
  rw [holomorphicGauge_exact b e hH (zero_mem _) Homogeneous.zero, map_zero, map_zero,
    and_iff_right rfl]

section Superpotential

variable (hH : 0 < H) (he : Even H) {w : MvPolynomial β ℂ}
  (hw : ∀ a, ∑ i, (∑ j, MvPolynomial.C (e.repr ⁅b a, e j⁆ i) * MvPolynomial.X j) *
    MvPolynomial.pderiv i w = 0)

include hH he hw

/-- **Superpotentials.** For `H` even and an invariant polynomial `w` on `V` the density
`½ b[c, c] + b[c, X] + w(X)` defines a theory if and only if `Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))`
for all `x ∈ L`. For `H = 2` this is the cancellation of the cubic anomaly. -/
theorem holomorphicGauge_superpotential_iff :
    (cotangent H 0 (parity α β)).Consistent (density b e (polynomial w)) ↔
      ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ (H + 1)) =
        LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ (H + 1)) := by
  rw [holomorphicGauge_exact b e hH (polynomial_base w)
    ((polynomial_even w).congr (by rw [pow_zero, add_zero, he.neg_one_pow])),
    charge_polynomial b e hw, map_zero, and_iff_right rfl]

/-- **Chern–Simons terms.** For `H` even, an invariant polynomial `w` on `V` and invariant bilinear
forms `K_z` on `L` the density `½ b[c, c] + b[c, X] + w(X) + ½ ∑_z K_z(c, ∂_z c)` defines a theory
if and only if `Tr_V(x^(H+1)) = Tr_L((ad x)^(H+1))` for all `x ∈ L`. -/
theorem holomorphicGauge_potential_iff {K : Fin H → LinearMap.BilinForm ℂ L}
    (hK : ∀ z x y u, K z ⁅x, y⁆ u = K z x ⁅y, u⁆) : (cotangent H 0 (parity α β)).Consistent
      (density b e (polynomial w + ∑ z, chernSimons b (K z) z)) ↔
        ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ (H + 1)) =
          LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ (H + 1)) := by
  rw [holomorphicGauge_exact b e hH (potential_base b w K) (potential_parity b (T := 0) he w K),
    charge_potential e hw hK, and_iff_right rfl]

omit hH he hw [Fintype α] [Fintype β] [LieModule ℂ L V] in
/-- If `L` has a nondegenerate invariant bilinear form, the odd powers of `ad x` have trace zero. -/
theorem trace_ad_odd [FiniteDimensional ℂ L] {B : LinearMap.BilinForm ℂ L} (hB : B.Nondegenerate)
    (hB' : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆) {n : ℕ} (hn : Odd n) (x : L) :
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ n) = 0 := by
  have h := trace_antisymmetric hB (fun _ : Fin n => LieAlgebra.ad ℂ L x) fun _ => hB' x
  rw [hn.neg_one_pow] at h
  simp only [Function.comp_def, List.ofFn_const, List.prod_replicate] at h
  linear_combination (2 : ℂ)⁻¹ * h

/-- If moreover `L` has a nondegenerate invariant bilinear form, the condition is
`Tr_V(x^(H+1)) = 0` for all `x ∈ L`. -/
theorem holomorphicGauge_chiral_iff {B : LinearMap.BilinForm ℂ L} (hB : B.Nondegenerate)
    (hB' : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆) :
    (cotangent H 0 (parity α β)).Consistent (density b e (polynomial w)) ↔
      ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ (H + 1)) = 0 := by
  have := b.finiteDimensional_of_finite
  refine (holomorphicGauge_superpotential_iff b e hH he hw).trans (forall_congr' fun x => ?_)
  rw [trace_ad_odd hB hB' he.add_one x]

end Superpotential

/-- **A sufficient condition for the traces of products.** Let `𝒬 W` be a total derivative, up to a
constant. For `x_0, …, x_H ∈ L` let `Tr_V(x_0 ⋯ x_H) - Tr_L(ad x_0 ⋯ ad x_H)` change its sign when
the order of the `x_k` is reversed. Then the density `½ b[c, c] + b[c, X] + W` defines a theory. -/
theorem holomorphicGauge (hH : 0 < H) {W : Alg (cotangentOdd H 0 (parity α β)) H}
    (hW : W ∈ baseJets H 0 (parity α β)) (hp : Homogeneous _ (H + 0) W)
    (hQ : (cotangent H 0 (parity α β)).localClass (charge b e W) = 0)
    (hD : ∀ x : Fin (H + 1) → L, traceDifference V x + traceDifference V (x ∘ Fin.rev) = 0) :
    (cotangent H 0 (parity α β)).Consistent (density b e W) :=
  (holomorphicGauge_exact b e hH hW hp).mpr ⟨hQ, trace_of_reversal hD⟩

section SelfDual

open MvPolynomial

variable {b e}

/-- The same for `H` even and an invariant superpotential. -/
theorem holomorphicGauge_superpotential (hH : 0 < H) (he : Even H) {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0)
    (hD : ∀ x : Fin (H + 1) → L, traceDifference V x + traceDifference V (x ∘ Fin.rev) = 0) :
    (cotangent H 0 (parity α β)).Consistent (density b e (polynomial w)) :=
  (holomorphicGauge_superpotential_iff b e hH he hw).mpr (trace_of_reversal hD)

/-- **Self-dual gauge theories.** Let `H` be even, and let `L` and `V` have nondegenerate invariant
bilinear forms. Then the density `½ b[c, c] + b[c, X] + w(X)` defines a theory for every invariant
polynomial `w` on `V`. -/
theorem holomorphicGauge_selfdual (hH : 0 < H) (he : Even H) {B : LinearMap.BilinForm ℂ L}
    (hB : B.Nondegenerate) (hB' : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆)
    {K : LinearMap.BilinForm ℂ V} (hK : K.Nondegenerate)
    (hK' : ∀ (x : L) (v w : V), K ⁅x, v⁆ w = -K v ⁅x, w⁆) {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0) :
    (cotangent H 0 (parity α β)).Consistent (density b e (polynomial w)) := by
  have := b.finiteDimensional_of_finite
  have := e.finiteDimensional_of_finite
  refine holomorphicGauge_superpotential hH he hw fun x => ?_
  have h1 := trace_antisymmetric hB (fun k => LieAlgebra.ad ℂ L (x k)) fun k => hB' (x k)
  have h2 := trace_antisymmetric hK (fun k => LieModule.toEnd ℂ L V (x k)) fun k => hK' (x k)
  rw [he.add_one.neg_one_pow] at h1 h2
  simp only [traceDifference, Function.comp_def] at h1 h2 ⊢
  linear_combination h2 - h1

/-- **The cubic anomaly.** For `H = 2` let `Tr_V(x³) = Tr_L((ad x)³)` for all `x ∈ L`. Then the
density `½ b[c, c] + b[c, X] + w(X)` defines a theory for every invariant polynomial `w` on `V`. -/
theorem holomorphicGauge_cubic {w : MvPolynomial β ℂ}
    (hw : ∀ a, ∑ i, (∑ j, C (e.repr ⁅b a, e j⁆ i) * X j) * pderiv i w = 0)
    (h : ∀ x : L, LinearMap.trace ℂ V (LieModule.toEnd ℂ L V x ^ 3) =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x ^ 3)) :
    (cotangent 2 0 (parity α β)).Consistent (density b e (polynomial w)) :=
  (holomorphicGauge_superpotential_iff b e two_pos even_two hw).mpr h

end SelfDual

/-- **Pure gauge theory.** For `H` even and a Lie algebra with nondegenerate Killing form the
density `½ b[c, c]` defines a theory. By Cartan's criterion these are the semisimple Lie
algebras. -/
theorem superYangMills [LieAlgebra.IsKilling ℂ L] (hH : 0 < H) (he : Even H) :
    (cotangent H 0 (parity α Empty)).Consistent
      (∑ a, antighost a * (2 : ℂ)⁻¹ • ∑ p, ∑ q, b.repr ⁅b p, b q⁆ a • (ghost p * ghost q)) := by
  have h := holomorphicGauge_selfdual (β := Empty) (b := b)
    (e := Module.Basis.empty (⊥ : LieSubmodule ℂ L L)) (K := 0) (w := 0) hH he
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) (fun x y z => ?_)
    ⟨fun v _ => Subsingleton.elim _ _, fun v _ => Subsingleton.elim _ _⟩ (fun x v w => by simp)
    fun a => by simp
  · rwa [map_zero, density, Fintype.sum_empty (ι := Empty), add_zero, add_zero] at h
  · have h1 := LieModule.traceForm_apply_lie_apply ℂ L L y x z
    rw [← lie_skew, map_neg, LinearMap.neg_apply]
    exact congrArg _ h1

/-- For `(H,T) = (1,0)` the density `½ b[c, c] + b[c, X] + W` defines a theory if and only if `𝒬 W`
is a total derivative, up to a constant, and the trace form of `V` is the Killing form of `L`. -/
theorem gaugedBetaGamma_iff {W : Alg (cotangentOdd 1 0 (parity α β)) 1}
    (hW : W ∈ baseJets 1 0 (parity α β)) (hp : Homogeneous _ (1 + 0) W) :
    (cotangent 1 0 (parity α β)).Consistent (density b e W) ↔
      (cotangent 1 0 (parity α β)).localClass (charge b e W) = 0 ∧
        LieModule.traceForm ℂ L V = killingForm ℂ L :=
  (holomorphicGauge_exact b e one_pos hW hp).trans
    (and_congr_right fun _ => (traceForm_eq_iff L V).symm)

/-- **Gauged `βγ` systems.** For `(H,T) = (1,0)` the density `½ b[c, c] + b[c, X]` defines a theory
if and only if the trace form of `V` is the Killing form of `L`. -/
theorem gaugedBetaGamma : (cotangent 1 0 (parity α β)).Consistent (density b e 0) ↔
    LieModule.traceForm ℂ L V = killingForm ℂ L := by
  rw [gaugedBetaGamma_iff b e (zero_mem _) Homogeneous.zero, map_zero, map_zero, and_iff_right rfl]

/-- A `βγ` system in the adjoint representation can be gauged, for every Lie algebra. -/
theorem gaugedBetaGamma_adjoint : (cotangent 1 0 (parity α α)).Consistent (density b b 0) :=
  (gaugedBetaGamma b b).mpr rfl

end HTProof.Pairing.Examples
end

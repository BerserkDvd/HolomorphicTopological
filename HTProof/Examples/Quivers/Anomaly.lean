module

public import HTProof.Examples.Quivers.Values
public import HTProof.Uniform.Eta

/-!
# Quiver gauge theories on `ℂ^H` for all sizes at once

Layer D, an example for M2 of `SPEC.md`, section 8, in which the graphs have loops. The quiver has gauge nodes, flavour
nodes and arrows, and the sizes of the matrices at the nodes are independent of each other. The coupling is `coupling`
in `Values.lean`, with any superpotential `W`. Without topological directions, that is for `T = 0` and `H ≥ 1`:

* `quiver_eta`: the vector field at this coupling is the anomaly at one loop times `x^(H+1)`. It has terms with one word
  and a variable `ν_c`, and terms with two words. It does not depend on `W`.
* `quiver_iff`: if `x^(H+1) ≠ 0`, the vector field is zero if and only if the arrows are balanced,
  `E(γ, c) + (-1)^(H+1) E(c, γ) = 0` for all gauge nodes `γ` and all nodes `c`. Here `E(c, d)` is the number of the
  arrows from `c` to `d`, minus one if `c = d` is a gauge node.
* `quiver_solution`: if the arrows are balanced, the value of the coupling defines a theory for all finite sets of
  indices, every even `ħ` and every superpotential.

For `T ≥ 1` the vector field is zero for every quiver and every superpotential (`quiver_topological`).

By M2 and M5 it is enough to know the values for all finite sets of indices and complex `ħ ≠ 0`. For these the theorem
`holomorphicGauge_eta` on gauge theories without topological directions is used, for the product of the Lie algebras of
matrices (`value_eta`), and for `T ≥ 1` the theorem `gauge_iff`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Equiv (Perm)
open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Examples.GaugeTheory (parity polynomial density)
open Pairing.Examples.HolomorphicGauge (loopClass loopClass_eq_zero_iff anomalySign density_parity)
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

variable {Γ F μ : Type} (a : Types μ (Γ ⊕ F)) {H : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-! ## The anomaly is a uniform interaction -/

section Membership

/-- A product of two words of ghosts, at least one of which is not empty, is zero or a product of words, each with the
ghosts of one gauge node, times a polynomial in the `ν_c`. -/
theorem nodeWords_cases {l l' : List (Fin H → ℕ)} (h : l ≠ [] ∨ l' ≠ []) (c d : Γ ⊕ F) :
    (wordClass (free Γ μ H 0).odd H).rTensor _ (nodeWord Γ F μ l c * nodeWord Γ F μ l' d) = 0 ∨
      ∃ (L : List (List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H))) (f : MvPolynomial (Option (Γ ⊕ F)) ℂ), L ≠ [] ∧
        (∀ w ∈ L, ∃ (γ : Γ) (u : List (Fin H → ℕ)), u ≠ [] ∧ w = u.map (ghostLetter γ)) ∧
        (L.map List.length).sum = l.length + l'.length ∧
        (wordClass (free Γ μ H 0).odd H).rTensor _ (nodeWord Γ F μ l c * nodeWord Γ F μ l' d) =
          wordsClass Γ μ 0 L ⊗ₜ[ℂ] f := by
  have h1 (γ : Γ) (l : List (Fin H → ℕ)) : wordClass (free Γ μ H 0).odd H (word _ (l.map (ghostLetter γ))) =
      wordsClass Γ μ 0 [l.map (ghostLetter γ)] := by rw [wordsClass, wordProduct_cons, wordProduct_nil, mul_one]
  by_cases hl : l = []
  · have hl' : l' ≠ [] := h.resolve_left (not_not.mpr hl)
    rw [hl, nodeWord, nodeWord, ite_eq_left rfl, ite_eq_right hl']
    rcases d with γ | f
    · refine .inr ⟨[l'.map (ghostLetter γ)], MvPolynomial.X (some c), List.cons_ne_nil _ _, ?_, by simp, ?_⟩
      · simpa using ⟨γ, l', hl', rfl⟩
      · rw [Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, h1]
    · exact .inl (by rw [Sum.elim_inr, mul_zero, map_zero])
  · by_cases hl' : l' = []
    · rw [hl', nodeWord, nodeWord, ite_eq_right hl, ite_eq_left rfl]
      rcases c with γ | f
      · refine .inr ⟨[l.map (ghostLetter γ)], MvPolynomial.X (some d), List.cons_ne_nil _ _, ?_, by simp, ?_⟩
        · simpa using ⟨γ, l, hl, rfl⟩
        · rw [Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, h1]
      · exact .inl (by rw [Sum.elim_inr, zero_mul, map_zero])
    · rw [nodeWord, nodeWord, ite_eq_right hl, ite_eq_right hl']
      rcases c with γ | f
      · rcases d with γ' | f
        · refine .inr ⟨[l.map (ghostLetter γ), l'.map (ghostLetter γ')], 1, List.cons_ne_nil _ _, ?_, by simp, ?_⟩
          · simpa using ⟨⟨γ, l, hl, rfl⟩, ⟨γ', l', hl', rfl⟩⟩
          · rw [Sum.elim_inl, Sum.elim_inl, Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
              wordsClass, wordProduct_cons, wordProduct_cons, wordProduct_nil, mul_one]
        · exact .inl (by rw [Sum.elim_inr, mul_zero, map_zero])
      · exact .inl (by rw [Sum.elim_inr, zero_mul, map_zero])

/-- The parity of a word of ghosts is the number of its letters. -/
theorem deg_ghosts (γ : Γ) (u : List (Fin H → ℕ)) :
    deg (letterOdd (free Γ μ H 0).odd H) (u.map (ghostLetter γ)) = u.length := by
  induction u with
  | nil => rfl
  | cons v u ih => rw [List.map_cons, deg_cons, ih, par_ghost, List.length_cons, add_comm]

/-- A word of ghosts is closed. -/
theorem closed_ghosts (γ : Γ) {u : List (Fin H → ℕ)} (hu : u ≠ []) :
    (letterTypes (types a) H).IsClosed (u.map (ghostLetter γ)) := by
  refine ⟨by simpa using hu, .inl γ, ?_⟩
  clear hu
  induction u with
  | nil => rfl
  | cons v u ih => exact ⟨rfl, ih⟩

/-- The product of two words of ghosts is a uniform interaction, if at least one of them is not empty. -/
theorem nodeWords_mem {l l' : List (Fin H → ℕ)} (h : l ≠ [] ∨ l' ≠ []) (c d : Γ ⊕ F) {x : R} (hx : x ∈ P.ideal)
    (he : P.parity x = x) : withParameter x
      ((wordClass (free Γ μ H 0).odd H).rTensor _ (nodeWord Γ F μ l c * nodeWord Γ F μ l' d)) ∈
        couplings (free Γ μ H 0).odd (types a) H P (fun _ => False) (l.length + l'.length) := by
  rcases nodeWords_cases (μ := μ) h c d with h1 | ⟨L, f, h0, h1, h2, h3⟩
  · rw [h1, map_zero]
    exact zero_mem _
  · rw [h3]
    refine words_mem h0 (fun w hw => ?_) ?_ f hx he
    · obtain ⟨γ, u, hu, rfl⟩ := h1 w hw
      exact closed_ghosts a γ hu
    · refine congrArg _ (Eq.trans ?_ h2)
      refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
      obtain ⟨γ, u, -, rfl⟩ := h1 w hw
      rw [deg_ghosts, List.length_map]

/-- One of the two words of `pairWords` is not empty. -/
theorem take_or_drop (u : Fin (H + 1) → Fin H → ℕ) (k : ℕ) :
    (List.ofFn u).take k ≠ [] ∨ (List.ofFn u).drop k ≠ [] := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  have h1 := List.take_append_drop k (List.ofFn u)
  rw [h.1, h.2] at h1
  have h2 := congrArg List.length h1
  simp at h2

theorem pairWords_mem (k : ℕ) (c d : Γ ⊕ F) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) :
    withParameter x (pairWords Γ F μ H k c d) ∈
      couplings (free Γ μ H 0).odd (types a) H P (fun _ => False) (H + 0 + 1) := by
  rw [pairWords, map_sum, map_sum]
  refine Submodule.sum_mem _ fun π _ => ?_
  rw [map_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h := nodeWords_mem a (P := P) (take_or_drop (gradientOrders π) k) c d hx he
  rwa [← List.length_append, List.take_append_drop, List.length_ofFn] at h

variable [Fintype Γ] [Fintype μ]

theorem anomaly_mem {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) : withParameter x (anomaly a) ∈
    couplings (free Γ μ H 0).odd (types a) H P (fun _ => False) (H + 0 + 1) := by
  rw [anomaly, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
  rw [map_smul, map_sub, map_sum, map_sum]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.sum_mem _ fun γ _ => pairWords_mem a k _ _ hx he)
    (Submodule.sum_mem _ fun i _ => pairWords_mem a k _ _ hx he))

end Membership

/-! ## The values -/

section Values

variable {I : Type} [Fintype I] {τ : I → Γ ⊕ F} (P)

/-- The value of a product of two words of ghosts. -/
theorem value_pairWords [Fintype Γ] [Fintype μ] (ħ : ℂ) (x : R) (k : ℕ) (c d : Γ ⊕ F) :
    value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber ħ) (withParameter x (pairWords Γ F μ H k c d)) =
      loopPair (Indices τ) a H k c d ⊗ₜ[ℂ] (algebraMap ℂ R ħ * x) := by
  rw [pairWords, map_sum, map_sum, map_sum, loopPair, map_sum, sum_tmul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, ← smul_tmul', value_nodeWords a P ħ x (take_or_drop _ k),
    List.map_take, List.map_drop, List.map_ofFn, List.map_ofFn]
  rfl

omit [Fintype I] in
/-- The two signs in the theorem on gauge theories. -/
theorem signs (H : ℕ) : loopSign (H + 0) * anomalySign H = (-1) ^ (H + 1) := by
  rw [loopSign, anomalySign, add_zero]
  rcases Nat.even_or_odd H with h | h
  · obtain ⟨n, rfl⟩ := h
    rw [ite_eq_left ⟨n, rfl⟩, show (n + n) / 2 = n by omega, (Even.add_self n).add_one.neg_one_pow]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [ite_eq_left (by omega), Even.neg_one_pow ⟨m, rfl⟩, one_mul]
    · rw [ite_eq_right (by omega), Odd.neg_one_pow ⟨m, rfl⟩, mul_one]
  · obtain ⟨n, rfl⟩ := h
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨n, rfl⟩), ite_eq_right (by omega), one_mul,
      Even.neg_one_pow ⟨n + 1, by ring⟩]

variable [Fintype Γ] [Fintype μ]

/-- The coefficient `1/(H+1)!` with the sign which compares the two forms of the anomaly. -/
theorem value_anomaly (hH : 0 < H) (ħ : ℂ) (x : R) :
    value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber ħ) (withParameter x (anomaly a)) =
      (((H + 1).factorial : ℂ)⁻¹ * loopSign (H + 0)) • loopClass H (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a)
        ⊗ₜ[ℂ] (algebraMap ℂ R ħ * x) := by
  have h1 (k : ℕ) (hk : k ∈ Finset.range (H + 2)) : ((-1) ^ (H + 1) * ((-1) ^ (H + 1 - k) * (H + 1).choose k) : ℂ) =
      (-1) ^ k * (H + 1).choose k := by
    have hk : k ≤ H + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc, ← pow_add]
    refine congrArg (· * _) ?_
    rw [show H + 1 + (H + 1 - k) = k + 2 * (H + 1 - k) by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have h2 (k : ℕ) (hk : k ∈ Finset.range (H + 2)) : value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber ħ)
      (withParameter x (((-1) ^ k * (H + 1).choose k : ℂ) • (∑ γ : Γ, pairWords Γ F μ H k (.inl γ) (.inl γ) -
        ∑ i, pairWords Γ F μ H k (a.src i) (a.tgt i)))) =
          (-1 : ℂ) ^ (H + 1) • (((-1) ^ (H + 1 - k) * (H + 1).choose k : ℂ) •
            (∑ γ : Γ, loopPair (Indices τ) a H k (.inl γ) (.inl γ) -
              ∑ i, loopPair (Indices τ) a H k (a.src i) (a.tgt i))) ⊗ₜ[ℂ] (algebraMap ℂ R ħ * x) := by
    rw [← smul_tmul', smul_smul, h1 k hk, map_smul, map_smul, map_sub, map_sub, map_sum, map_sum, map_sum, map_sum,
      sub_tmul, sum_tmul, sum_tmul]
    exact congrArg (_ • ·) (congrArg₂ (· - ·) (Finset.sum_congr rfl fun γ _ => value_pairWords a P ħ x k _ _)
      (Finset.sum_congr rfl fun i _ => value_pairWords a P ħ x k _ _))
  rw [loopClass_quiver _ _ hH, ← smul_tmul', smul_smul, mul_assoc, signs, anomaly, map_smul, map_smul, mul_smul,
    map_sum, map_sum, sum_tmul, Finset.sum_congr rfl h2, ← Finset.smul_sum]

variable {P} {T : ℕ}

/-- **The value of the coupling** is the density of the gauge theory of the matrices with an invariant polynomial in the
matter fields. -/
theorem value_coupling (hd : 0 < H + T) {W : Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    (hW : W ∈ potentials a H T) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) (ħ : ℂ) :
    ∃ w : MvPolynomial (Components (Indices τ) a) ℂ,
      Pairing.Examples.GaugeTheory.charge (H := H) (T := T) (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a)
        (polynomial w) = 0 ∧ Homogeneous (Entries (Indices τ) a H T).odd (H + T) (polynomial w) ∧
          value (Entries (Indices τ) a H T) (names a H T τ) (P.atNumber ħ) (coupling a P hd hW hx he).val =
            (Entries (Indices τ) a H T).localClass
              (density (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) (polynomial w)) ⊗ₜ[ℂ] x := by
  obtain ⟨w, hw, hw', hwx⟩ := value_potential (τ := τ) P ħ hW
  refine ⟨w, Pairing.Examples.GaugeTheory.charge_polynomial _ _ fun s => (variation_eq s w).trans (hw s), ?_, ?_⟩
  · rcases hw' with h | h
    · rw [show polynomial w = 0 from (congrArg _ h).trans (map_zero _)]
      exact Homogeneous.zero
    · exact (Pairing.Examples.GaugeTheory.polynomial_even w).congr (by rw [pow_zero, h.neg_one_pow])
  · change value _ _ _ (withParameter x (_ + W)) = _
    rw [map_add, map_add, value_gaugeTerms, hwx, ← add_tmul, ← map_add]
    refine congrArg (fun y => (Entries (Indices τ) a H T).localClass y ⊗ₜ[ℂ] x) ?_
    rw [density, density, add_zero]

/-- The gauge theory of the matrices with an invariant polynomial defines a theory, if there is a topological direction
or if the arrows are balanced. -/
theorem consistent_density [Fintype F] (hd : 0 < H + T) (h : 1 ≤ T ∨ T = 0 ∧ Balanced a (H + 1))
    {w : MvPolynomial (Components (Indices τ) a) ℂ} (hc : Pairing.Examples.GaugeTheory.charge (H := H) (T := T)
      (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) (polynomial w) = 0)
    (hp : Homogeneous (Entries (Indices τ) a H T).odd (H + T) (polynomial w)) : (Entries (Indices τ) a H T).Consistent
      (density (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) (polynomial w)) := by
  have hb := Pairing.Examples.GaugeTheory.polynomial_base (H := H) (T := T) (α := Ghosts (Indices τ)) w
  rcases h with h | ⟨rfl, h⟩
  · exact (Pairing.Examples.gauge_iff _ _ h hb hp).mpr (by rw [hc, map_zero])
  · exact (Pairing.Examples.holomorphicGauge_exact _ _ hd hb hp).mpr
      ⟨by rw [hc, map_zero], h.trace_eq (Nat.succ_pos H)⟩

/-- **The value of the vector field** at a complex loop parameter is the anomaly at one loop of the gauge theory of the
matrices. The superpotential does not contribute, because it is invariant. -/
theorem value_eta (hH : 0 < H) {W : Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    (hW : W ∈ potentials a H 0) {x : R} (hx : x ∈ P.ideal) (he : P.parity x = x) (ħ : ℂ) :
    value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber ħ) (eta (by omega) (free_compatible H 0)
      (types_opposite a H 0) (coupling a P hH hW hx he)).val =
        (((H + 1).factorial : ℂ)⁻¹ * loopSign (H + 0)) •
          loopClass H (gaugeBasis (Indices τ)) (fieldBasis (Indices τ) a) ⊗ₜ[ℂ] (algebraMap ℂ R ħ * x ^ (H + 1)) := by
  obtain ⟨f, hf, hg⟩ := (coupling a P hH hW hx he).exists_family
  rw [eta_eq _ _ _ _ hf hg P.nil]
  let Q := P.atNumber ħ
  let b := gaugeBasis (Indices τ)
  let e := fieldBasis (Indices τ) a
  obtain ⟨w, hc, hp, hv⟩ := value_coupling (τ := τ) a hH hW hx he ħ
  have hb := Pairing.Examples.GaugeTheory.polynomial_base (H := H) (T := 0) (α := Ghosts (Indices τ)) w
  refine (TraceFamily.Good.eta_value (P := Q) (by omega) (types_opposite a H 0) hf (cotangent_compatible H 0 _)
    (names a H 0 τ) (names_respects a H 0 τ) (loopSign (H + 0)) P.nil
      ((Entries (Indices τ) a H 0).coupling Q (density_parity b e hH hb hp) hx he) (by rw [hg]; exact hv.symm)).trans ?_
  refine (Pairing.Examples.holomorphicGauge_eta b e hH hb hp (Q.withLoop (loopSign (H + 0))) hx he).trans ?_
  rw [hc, map_zero, zero_tmul, smul_zero, zero_add]
  change (((H + 1).factorial : ℂ)⁻¹) • _ ⊗ₜ[ℂ] ((loopSign (H + 0) • algebraMap ℂ R ħ) * x ^ (H + 1)) = _
  rw [smul_mul_assoc, tmul_smul, smul_smul]

end Values

/-! ## The vector field -/

section Theory

variable [Fintype Γ] [Fintype μ] (hH : 0 < H)
  {W : Classes (free Γ μ H 0).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ} (hW : W ∈ potentials a H 0) {x : R}
  (hx : x ∈ P.ideal) (he : P.parity x = x)

/-- **The vector field of a quiver gauge theory on `ℂ^H`, for all sizes at once.** It is the anomaly at one loop times
`x^(H+1)`, for every superpotential. -/
theorem quiver_eta : (eta (by omega) (free_compatible H 0) (types_opposite a H 0) (coupling a P hH hW hx he)).val =
    withParameter (x ^ (H + 1)) (anomaly a) :=
  sub_eq_zero.mp (eq_zero_of_values (P := P) (free := fun _ => False) (d := H + 0 + 1)
    (sub_mem (Subtype.property _) (anomaly_mem a (P.ideal.pow_mem_of_mem hx _ (Nat.succ_pos H)) (by rw [map_pow, he])))
    fun I _ τ => ⟨_, 0, Entries (Indices τ) a H 0, names a H 0 τ, fun ħ _ => by
      rw [map_sub, value_eta, value_anomaly a P hH, sub_self]⟩)

variable {a} in
/-- If the arrows are balanced, the vector field is zero. -/
theorem quiver_zero [Fintype F] (h : Balanced a (H + 1)) :
    eta (by omega) (free_compatible H 0) (types_opposite a H 0) (coupling a P hH hW hx he) = 0 := by
  refine Subtype.ext (eq_zero_of_values (P := P) (free := fun _ => False) (d := H + 0 + 1) (Subtype.property _)
    fun I _ τ => ⟨_, 0, Entries (Indices τ) a H 0, names a H 0 τ, fun ħ _ => ?_⟩)
  rw [value_eta, (loopClass_eq_zero_iff _ _ hH).mpr (h.trace_eq (Nat.succ_pos H)), zero_tmul, smul_zero]

/-- If the value of the vector field is zero for a finite set of indices, the traces of the powers are the same. -/
theorem traces_of_value (h0 : x ^ (H + 1) ≠ 0) {I : Type} [Fintype I] {τ : I → Γ ⊕ F}
    (h : value (Entries (Indices τ) a H 0) (names a H 0 τ) (P.atNumber 1) (eta (by omega) (free_compatible H 0)
      (types_opposite a H 0) (coupling a P hH hW hx he)).val = 0) (y : Gauge (Indices τ)) :
    LinearMap.trace ℂ (Fields (Indices τ) a)
        (LieModule.toEnd ℂ (Gauge (Indices τ)) (Fields (Indices τ) a) y ^ (H + 1)) =
      LinearMap.trace ℂ (Gauge (Indices τ)) (LieAlgebra.ad ℂ (Gauge (Indices τ)) y ^ (H + 1)) := by
  rw [value_eta, map_one, one_mul] at h
  have h2 : loopSign (H + 0) ≠ 0 := by
    rw [loopSign]
    split_ifs
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact one_ne_zero
  have h3 := (smul_eq_zero.mp h).resolve_left
    (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) h2)
  exact (loopClass_eq_zero_iff _ _ hH).mp (PairingData.zero_of_tmul h0 h3) y

/-- **The criterion.** If `x^(H+1) ≠ 0`, the coupling is a zero of the vector field if and only if the arrows are
balanced: `E(γ, c) + (-1)^(H+1) E(c, γ) = 0` for all gauge nodes `γ` and all nodes `c`. The superpotential plays no
role. -/
theorem quiver_iff [Fintype F] (h0 : x ^ (H + 1) ≠ 0) :
    eta (by omega) (free_compatible H 0) (types_opposite a H 0) (coupling a P hH hW hx he) = 0 ↔
      Balanced a (H + 1) := by
  refine ⟨fun h => (trace_iff (Nat.succ_pos H)).mp fun I _ τ => ?_, quiver_zero hH hW hx he⟩
  exact traces_of_value a hH hW hx he h0 (by rw [h]; exact map_zero _)

variable {a} in
/-- **If the arrows are balanced, the quiver defines a theory for all sizes**: for all finite sets of indices, every
even `ħ` and every superpotential. -/
theorem quiver_solution [Fintype F] (h : Balanced a (H + 1)) (I : Type) [Fintype I] (τ : I → Γ ⊕ F) (ħ : R)
    (hħ : P.parity ħ = ħ) : Bulk.Solution ((free Γ μ H 0).matrices (types a) τ) (by omega)
      (matrices_compatible (types a) τ (free_compatible H 0)) (P.atLoop ħ hħ) ((coupling a P hH hW hx he).ev τ ħ hħ) :=
  (solution_iff (by omega) (free_compatible H 0) (types_opposite a H 0) _).mp (quiver_zero hH hW hx he h) I τ ħ hħ

/-- **With a topological direction every quiver defines a theory for all sizes.** For `T ≥ 1` the vector field is zero
for every quiver and every superpotential. -/
theorem quiver_topological [Fintype F] {T : ℕ} (hT : 1 ≤ T)
    {W : Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ} (hW : W ∈ potentials a H T) :
    eta (Nat.add_pos_right H hT) (free_compatible H T) (types_opposite a H T)
      (coupling a P (Nat.add_pos_right H hT) hW hx he) = 0 := by
  refine Subtype.ext (eq_zero_of_values (P := P) (free := fun _ => False) (d := H + T + 1) (Subtype.property _)
    fun I _ τ => ⟨_, T, Entries (Indices τ) a H T, names a H T τ, fun ħ _ => ?_⟩)
  obtain ⟨f, hf, hg⟩ := (coupling a P (by omega) hW hx he).exists_family
  rw [eta_eq _ _ _ _ hf hg P.nil]
  obtain ⟨w, hc, hp, hv⟩ := value_coupling (τ := τ) a (by omega) hW hx he ħ
  obtain ⟨hd, hG, hF, h⟩ := consistent_density a (by omega) (.inl hT) hc hp
  refine (TraceFamily.Good.eta_value (P := P.atNumber ħ) (by omega) (types_opposite a H T) hf hG
    (names a H T τ) (names_respects a H T τ) (loopSign (H + T)) P.nil
      ((Entries (Indices τ) a H T).coupling (P.atNumber ħ) hF hx he) (by rw [hg]; exact hv.symm)).trans ?_
  exact congrArg Subtype.val (h R ((P.atNumber ħ).withLoop (loopSign (H + T))) x hx he)

end Theory

end HTProof.Uniform.Quiver
end

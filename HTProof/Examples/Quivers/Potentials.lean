module

public import HTProof.Uniform.ComplexCoefficients
public import HTProof.Examples.Quivers.Entries
public import HTProof.Uniform.Values

/-!
# Superpotentials of a quiver gauge theory

Layer D, for the examples of section 8 of `SPEC.md`. The notation is that of `Traces.lean` and `Entries.lean`. A
**superpotential** is a combination of products of closed paths of arrows, with coefficients in the polynomials in `ħ²`
and the `ν_c` (`potentials`). The matter fields are even, so there are superpotentials only for even `H + T`. For given
sizes it is a polynomial in the entries of the matter fields.

* `variation_traces`: a product of traces along closed paths is invariant under the gauge algebra. The variation of a
  matter field is a commutator with a matrix unit (`variation_generic`).
* `value_potential`: so the value of a superpotential is an invariant polynomial, for all sizes and complex `ħ`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform.Quiver

open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Examples.GaugeTheory (parity matter polynomial)
open Strings.Lines (sizes)
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] action action_module

/-! ## Invariant polynomials -/

section Invariant

variable {Γ F μ I : Type} {a : Types μ (Γ ⊕ F)} [Fintype Γ] [Fintype μ] [Fintype I] {τ : I → Γ ⊕ F}

variable (a τ) in
/-- The matrix of a matter field with entries in the polynomials. Its rows and columns are all indices. -/
def genericMatrix (i : μ) : Matrix I I (MvPolynomial (Components (Indices τ) a) ℂ) := .of fun p q =>
  if h : τ p = a.src i ∧ τ q = a.tgt i then MvPolynomial.X ⟨i, ⟨p, h.1⟩, ⟨q, h.2⟩⟩ else 0

variable (a) in
/-- **The variation of polynomials in the matter fields** under an element of the basis of the gauge algebra. -/
def variation (s : Ghosts (Indices τ)) :
    Derivation ℂ (MvPolynomial (Components (Indices τ) a) ℂ) (MvPolynomial (Components (Indices τ) a) ℂ) :=
  MvPolynomial.mkDerivation ℂ fun t => ∑ t', MvPolynomial.C ((fieldBasis (Indices τ) a).repr
    ⁅gaugeBasis (Indices τ) s, fieldBasis (Indices τ) a t'⁆ t) * MvPolynomial.X t'

omit [Fintype μ] in
/-- The matrix units at a node. -/
theorem node_units (s : Ghosts (Indices τ)) (c : Γ ⊕ F) (p r : Indices τ c) :
    node (gaugeBasis (Indices τ) s) c p r = if p.1 = s.2.1.1 ∧ r.1 = s.2.2.1 then 1 else 0 := by
  obtain ⟨γ, p₀, q₀⟩ := s
  rcases c with γ' | f
  · change gaugeBasis (Indices τ) ⟨γ, p₀, q₀⟩ γ' p r = _
    rw [gaugeBasis_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · obtain rfl : γ = γ' := congrArg Sigma.fst h
      have h1 := eq_of_heq (Sigma.mk.inj h).2
      exact ⟨congrArg (fun x => x.1.1) h1.symm, congrArg (fun x => x.2.1) h1.symm⟩
    · obtain rfl : γ = γ' := Sum.inl_injective (p₀.2.symm.trans ((congrArg τ h.1).symm.trans p.2))
      obtain rfl : p = p₀ := Subtype.ext h.1
      obtain rfl : r = q₀ := Subtype.ext h.2
      rfl
  · refine (ite_eq_right fun h => ?_).symm
    exact Sum.inr_ne_inl (p.2.symm.trans ((congrArg τ h.1).trans p₀.2))

omit [Fintype Γ] [Fintype μ] in
theorem sum_single_index {M : Type*} [AddCommMonoid M] {c : Γ ⊕ F} (T : Indices τ c → M) (q : I) :
    ∑ r, (if r.1 = q then T r else 0) = if h : τ q = c then T ⟨q, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨q, h⟩ (fun r _ hr => ite_eq_right fun h' => hr (Subtype.ext h'))
      fun h' => absurd (Finset.mem_univ _) h', ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun r _ => ite_eq_right fun h' : r.1 = q => h ((congrArg τ h').symm.trans r.2)

/-- The variation of a matter field is the commutator with a matrix unit. -/
theorem variation_generic (s : Ghosts (Indices τ)) (i : μ) : (genericMatrix a τ i).map (variation a s) =
    Matrix.single s.2.1.1 s.2.2.1 1 * genericMatrix a τ i - genericMatrix a τ i * Matrix.single s.2.1.1 s.2.2.1 1 := by
  let M := genericMatrix a τ i
  have hM (p q : I) (h : ¬(τ p = a.src i ∧ τ q = a.tgt i)) : M p q = 0 := dite_eq_right h
  have hM' {p q : I} (h : τ p = a.src i) (h' : τ q = a.tgt i) : M p q = MvPolynomial.X ⟨i, ⟨p, h⟩, ⟨q, h'⟩⟩ :=
    dite_eq_left ⟨h, h'⟩
  have h1 (p q : I) : (Matrix.single s.2.1.1 s.2.2.1 (1 : MvPolynomial (Components (Indices τ) a) ℂ) * M) p q =
      if p = s.2.1.1 then M s.2.2.1 q else 0 := by
    split_ifs with h
    · rw [h, Matrix.single_mul_apply_same, one_mul]
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  have h2 (p q : I) : (M * Matrix.single s.2.1.1 s.2.2.1 (1 : MvPolynomial (Components (Indices τ) a) ℂ)) p q =
      if q = s.2.2.1 then M p s.2.1.1 else 0 := by
    split_ifs with h
    · rw [h, Matrix.mul_single_apply_same, mul_one]
    · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _
  ext1 p q
  rw [Matrix.map_apply, Matrix.sub_apply, h1, h2]
  by_cases h : τ p = a.src i ∧ τ q = a.tgt i
  · rw [show genericMatrix a τ i p q = _ from hM' h.1 h.2, variation, MvPolynomial.mkDerivation_X]
    have h3 : ∑ t', MvPolynomial.C ((fieldBasis (Indices τ) a).repr
        ⁅gaugeBasis (Indices τ) s, fieldBasis (Indices τ) a t'⁆ ⟨i, ⟨p, h.1⟩, ⟨q, h.2⟩⟩) * MvPolynomial.X t' =
          ∑ r, MvPolynomial.C (node (gaugeBasis (Indices τ) s) (a.src i) ⟨p, h.1⟩ r) *
              MvPolynomial.X (⟨i, r, ⟨q, h.2⟩⟩ : Components (Indices τ) a) -
            ∑ r, MvPolynomial.C (node (gaugeBasis (Indices τ) s) (a.tgt i) r ⟨q, h.2⟩) *
              MvPolynomial.X (⟨i, ⟨p, h.1⟩, r⟩ : Components (Indices τ) a) := by
      simp only [repr_action, map_sub, map_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, apply_ite MvPolynomial.C, map_zero]
      rw [Finset.sum_comm, Finset.sum_comm (t := Finset.univ (α := Indices τ (a.tgt i)))]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h3]
    refine congrArg₂ (· - ·) ?_ ?_
    · simp only [node_units, apply_ite MvPolynomial.C, map_one, map_zero, ite_mul, one_mul, zero_mul, ite_and]
      split_ifs with hp
      · rw [sum_single_index]
        by_cases hq : τ s.2.2.1 = a.src i
        · rw [dite_eq_left hq]
          exact (hM' hq h.2).symm
        · rw [dite_eq_right hq]
          exact (hM _ _ fun h' => hq h'.1).symm
      · exact Finset.sum_const_zero
    · simp only [node_units, apply_ite MvPolynomial.C, map_one, map_zero, ite_mul, one_mul, zero_mul,
        and_comm (b := q = s.2.2.1), ite_and]
      split_ifs with hp
      · rw [sum_single_index]
        by_cases hq : τ s.2.1.1 = a.tgt i
        · rw [dite_eq_left hq]
          exact (hM' h.1 hq).symm
        · rw [dite_eq_right hq]
          exact (hM _ _ fun h' => hq h'.2).symm
      · exact Finset.sum_const_zero
  · have hs : τ s.2.1.1 = τ s.2.2.1 := s.2.1.2.trans s.2.2.2.symm
    have h3 : (if p = s.2.1.1 then M s.2.2.1 q else 0) = 0 := by
      split_ifs with hp
      · exact hM _ _ fun h' => h ⟨(congrArg τ hp).trans (hs.trans h'.1), h'.2⟩
      · rfl
    have h4 : (if q = s.2.2.1 then M p s.2.1.1 else 0) = 0 := by
      split_ifs with hq
      · exact hM _ _ fun h' => h ⟨h'.1, (congrArg τ hq).trans (hs.symm.trans h'.2)⟩
      · rfl
    rw [show genericMatrix a τ i p q = 0 from hM p q h, map_zero, h3, h4, sub_zero]

/-- **A derivation which acts on matrices as a commutator annihilates the trace of a product of them.** -/
theorem derivation_trace_list {A n : Type*} [CommRing A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
    (D : Derivation ℂ A A) (N : Matrix n n A) {l : List (Matrix n n A)} (h : ∀ M ∈ l, M.map D = N * M - M * N) :
    D l.prod.trace = 0 := by
  have h1 {l : List (Matrix n n A)} (h : ∀ M ∈ l, M.map D = N * M - M * N) :
      l.prod.map D = N * l.prod - l.prod * N := by
    induction l with
    | nil =>
      ext i j
      rw [List.prod_nil, mul_one, one_mul, sub_self, Matrix.map_apply, Matrix.one_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero D
    | cons M l ih =>
      have h2 : (M * l.prod).map D = M.map D * l.prod + M * l.prod.map D := by
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.add_apply,
          Finset.sum_add_distrib]
        rw [add_comm]
        exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      rw [List.prod_cons, h2, h M List.mem_cons_self, ih fun M' h' => h M' (List.mem_cons_of_mem _ h')]
      noncomm_ring
  have h2 : D l.prod.trace = (l.prod.map D).trace := map_sum D _ _
  rw [h2, h1 h, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The product of the traces of the matrices along some words of arrows is invariant. -/
theorem variation_traces (s : Ghosts (Indices τ)) (L : List (List μ)) :
    variation a s (L.map fun w => (w.map (genericMatrix a τ)).prod.trace).prod = 0 := by
  induction L with
  | nil => exact Derivation.map_one_eq_zero _
  | cons w L ih =>
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, ih, smul_zero, zero_add,
      derivation_trace_list (variation a s) (Matrix.single s.2.1.1 s.2.2.1 1), smul_zero]
    simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    exact variation_generic s i

/-- The variation as a sum over partial derivatives. -/
theorem variation_eq (s : Ghosts (Indices τ)) (w : MvPolynomial (Components (Indices τ) a) ℂ) :
    ∑ t, (∑ t', MvPolynomial.C ((fieldBasis (Indices τ) a).repr ⁅gaugeBasis (Indices τ) s,
      fieldBasis (Indices τ) a t'⁆ t) * MvPolynomial.X t') * MvPolynomial.pderiv t w = variation a s w := by
  induction w using MvPolynomial.induction_on with
  | C z => simp only [MvPolynomial.derivation_C, mul_zero, Finset.sum_const_zero]
  | add u v hu hv => simp only [map_add, mul_add, Finset.sum_add_distrib, hu, hv]
  | mul_X u t hu =>
    rw [Derivation.leibniz, ← hu, variation, MvPolynomial.mkDerivation_X]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine congrArg₂ (· + ·) (mul_comm _ _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ => by ring

end Invariant

/-! ## Superpotentials -/

section Potentials

variable {Γ F μ : Type} (a : Types μ (Γ ⊕ F)) (H T : ℕ)

variable (Γ μ) in
/-- The product of the given cyclic words, as an interaction. -/
abbrev wordsClass {H : ℕ} (L : List (List (Jet ((Γ ⊕ μ) ⊕ (Γ ⊕ μ)) H))) : Classes (free Γ μ H T).odd H :=
  wordClass _ H (wordProduct _ L)

/-- **The superpotentials** of a quiver: the combinations of products of closed paths of arrows, with coefficients in
the polynomials in `ħ²` and the `ν_c`. They exist only for even `H + T`, because the matter fields are even. -/
def potentials : Submodule ℂ (Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ) :=
  Submodule.span ℂ {y | Even (H + T) ∧ ∃ (L : List (List μ)) (f : MvPolynomial (Option (Γ ⊕ F)) ℂ),
    L ≠ [] ∧ (∀ w ∈ L, a.IsClosed w) ∧ y = wordsClass Γ μ T (L.map (List.map fieldLetter)) ⊗ₜ[ℂ] f}

variable {a H T}

/-- For odd `H + T` there is no superpotential. -/
theorem potentials_odd (hH : ¬Even (H + T)) : potentials a H T = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro y ⟨h, -⟩
  exact absurd h hH

variable {I : Type} [Fintype I] {τ : I → Γ ⊕ F}

omit [Fintype I] in
/-- The matrix of the letter `X_i`. -/
theorem block_generic (i : μ) : block (names a H T τ) (fieldLetter i) =
    (genericMatrix a τ i).map (polynomial (H := H) (T := T) (α := Ghosts (Indices τ))) := by
  ext1 p q
  rw [Matrix.map_apply]
  by_cases h : τ p = a.src i ∧ τ q = a.tgt i
  · rw [show genericMatrix a τ i p q = MvPolynomial.X ⟨i, ⟨p, h.1⟩, ⟨q, h.2⟩⟩ from dite_eq_left h]
    have h1 : block (names a H T τ) (fieldLetter i) p q = matter ⟨i, ⟨p, h.1⟩, ⟨q, h.2⟩⟩ :=
      congrFun (congrFun (block_field (H := H) i) ⟨p, h.1⟩) ⟨q, h.2⟩
    exact h1.trans (centralEval_X matter _ _).symm
  · refine (block_zero (names a H T τ) (j := fieldLetter i) h).trans ?_
    rw [show genericMatrix a τ i p q = 0 from dite_eq_right h, map_zero]

variable (a τ) in
/-- The product of the traces of the matter fields along some words of arrows, as a polynomial. -/
def tracePolynomial (L : List (List μ)) : MvPolynomial (Components (Indices τ) a) ℂ :=
  (L.map fun w => (w.map (genericMatrix a τ)).prod.trace).prod

theorem polynomial_traces (L : List (List μ)) : polynomial (H := H) (T := T) (α := Ghosts (Indices τ))
    (tracePolynomial a τ L) = ((L.map (List.map fieldLetter)).map fun w =>
      (Strings.product (block (names a H T τ)) w).trace).prod := by
  let φ := polynomial (H := H) (T := T) (α := Ghosts (Indices τ)) (β := Components (Indices τ) a)
  rw [tracePolynomial, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
  change φ (w.map (genericMatrix a τ)).prod.trace = ((w.map fieldLetter).map (block (names a H T τ))).prod.trace
  have h1 : ((w.map fieldLetter).map (block (names a H T τ))) =
      (w.map (genericMatrix a τ)).map φ.toRingHom.mapMatrix := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => block_generic i
  rw [h1, ← map_list_prod]
  exact map_sum φ _ _

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)

/-- The value of a coefficient `f r` at a complex loop parameter. -/
theorem value_number {A : Type} (ħ : ℂ) (N : A → ℕ) (f : MvPolynomial (Option A) ℂ) (r : R) :
    Coeff.value (P.atNumber ħ) N (f ⊗ₜ[ℂ] r) =
      MvPolynomial.eval (fun v : Option A => v.elim (ħ ^ 2) fun c => (N c : ℂ) * ħ) f • r := by
  have h := MvPolynomial.comp_aeval_apply (fun v : Option A => v.elim (ħ ^ 2) fun c => (N c : ℂ) * ħ)
    (Algebra.ofId ℂ (Subalgebra.center ℂ R)) f
  have h1 : MvPolynomial.aeval (Coeff.point (P.atNumber ħ) N) f = algebraMap ℂ (Subalgebra.center ℂ R)
      (MvPolynomial.eval (fun v : Option A => v.elim (ħ ^ 2) fun c => (N c : ℂ) * ħ) f) := by
    refine Eq.trans (congrArg (fun y => MvPolynomial.aeval y f) (funext fun v => ?_)) h.symm
    cases v with
    | none => exact Subtype.ext (map_pow (algebraMap ℂ R) ħ 2).symm
    | some c =>
      refine Subtype.ext ?_
      change ((N c : Subalgebra.center ℂ R) : R) * algebraMap ℂ R ħ = algebraMap ℂ R (N c * ħ)
      rw [map_mul, map_natCast]
      exact congrArg (· * _) (map_natCast (Subalgebra.center ℂ R).val (N c))
  rw [Coeff.value_tmul, h1, Algebra.smul_def]
  rfl

/-- **The value of a superpotential** at a complex loop parameter is an invariant polynomial in the matter fields. -/
theorem value_potential (ħ : ℂ) {W : Classes (free Γ μ H T).odd H ⊗[ℂ] MvPolynomial (Option (Γ ⊕ F)) ℂ}
    [Fintype Γ] [Fintype μ] (hW : W ∈ potentials a H T) : ∃ w : MvPolynomial (Components (Indices τ) a) ℂ,
      (∀ s, variation a s w = 0) ∧ (w = 0 ∨ Even (H + T)) ∧ ∀ x : R,
        value (Entries (Indices τ) a H T) (names a H T τ) (P.atNumber ħ) (withParameter x W) =
          (Entries (Indices τ) a H T).localClass (polynomial w) ⊗ₜ[ℂ] x := by
  induction hW using Submodule.span_induction with
  | zero => exact ⟨0, fun s => map_zero _, .inl rfl, fun x => by simp only [map_zero, zero_tmul]⟩
  | add u v _ _ hu hv =>
    obtain ⟨w, h1, h2, h3⟩ := hu
    obtain ⟨w', h1', h2', h3'⟩ := hv
    refine ⟨w + w', fun s => by rw [map_add, h1, h1', add_zero], ?_, fun x => ?_⟩
    · rcases h2 with rfl | h2
      · rcases h2' with rfl | h2'
        · exact .inl (add_zero _)
        · exact .inr h2'
      · exact .inr h2
    · rw [map_add, map_add, h3, h3', map_add, map_add, add_tmul]
  | smul z u _ hu =>
    obtain ⟨w, h1, h2, h3⟩ := hu
    refine ⟨z • w, fun s => by rw [(variation a s).map_smul, h1, smul_zero],
      h2.imp_left fun h => by rw [h, smul_zero], fun x => ?_⟩
    rw [map_smul, map_smul, h3, map_smul, map_smul, smul_tmul']
  | mem u hu =>
    obtain ⟨hH, L, f, h0, -, rfl⟩ := hu
    refine ⟨(ħ ^ (L.length - 1) * MvPolynomial.eval (fun v : Option (Γ ⊕ F) =>
      v.elim (ħ ^ 2) fun c => (sizes τ c : ℂ) * ħ) f) • tracePolynomial a τ L, fun s => ?_, .inr hH, fun x => ?_⟩
    · rw [(variation a s).map_smul, tracePolynomial, variation_traces, smul_zero]
    · rw [withParameter_tmul, value_words, ← polynomial_traces, value_number, map_smul, map_smul, List.length_map]
      change _ ⊗ₜ[ℂ] (algebraMap ℂ R ħ ^ (L.length - 1) * _) = _
      rw [← map_pow, ← Algebra.smul_def, smul_smul, tmul_smul, smul_tmul']

end Potentials

end HTProof.Uniform.Quiver
end

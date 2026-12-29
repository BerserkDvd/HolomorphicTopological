module

public import HTProof.Examples.ChargedPotential
public import HTProof.Examples.GaugeTheory
public import HTProof.Fields.PairedFields

/-!
# The coefficients of an operator in given letters

Layer D, for the examples of statements D8 and D9 of `SPEC.md`. There an operator which vanishes, or
whose class modulo total derivatives and constants vanishes, gives equations for its coefficients.
This file contains the comparison of coefficients for operators of low order in odd letters, whose
coefficients are polynomials in even letters.

* Different polynomials in different even jets are different operators (`centralEval_injective`).
* `∑ k_ij u_i u_j + ∑ u_i P_i(x) + Q(x)`, with different odd jets `u_i` and different even jets
  `x_j`, is zero if and only if `k` is symmetric and the polynomials `P_i` and `Q` are zero
  (`quadratic_zero_iff`).
* An operator in the letters without derivatives, and without constant term, is a total derivative
  up to a constant only if it is zero (`class_underived`). This gives the same criteria for the
  classes (`class_quadratic_zero_iff`, `class_bilin_zero_iff`, `class_linear_zero_iff`).
* The class of `∑ k_pqr c^p c^q c^r` is zero only if the antisymmetrization of `k` is zero
  (`cubic_class`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Examples.Coefficients

open Operator Operator.PairingData MvPolynomial GaugeTheory
open scoped Classical

section Coefficients

variable {ι γ I : Type} {odd : ι → Bool} {H : ℕ}

/-- The operators given by a family of jets. -/
abbrev jets (odd : ι → Bool) (x : γ → Jet ι H) (j : γ) : Alg odd H := jet odd (x j).1 (x j).2

section Evaluate

variable {x : γ → Jet ι H} (hx : ∀ j, odd (x j).1 = false)

/-- The algebra map to the polynomials which sends the even jets `x_j` to the variables and all
other jets to zero. -/
def toPolynomial : Alg odd H →ₐ[ℂ] MvPolynomial γ ℂ :=
  Operator.lift odd (fun i p => Function.extend x X 0 (i, p)) fun i j p q => by
    unfold exchange
    split_ifs with h
    · have h0 : Function.extend x (X : γ → MvPolynomial γ ℂ) 0 (i, p) = 0 :=
        Function.extend_apply' _ _ _ (by
          rintro ⟨c, hc⟩
          have := hx c
          rw [hc, h.1] at this
          exact absurd this (by decide))
      rw [h0, zero_mul, mul_zero, smul_zero]
    · rw [one_smul, mul_comm]

theorem toPolynomial_jet (hj : Function.Injective x) (j : γ) :
    toPolynomial hx (jets odd x j) = X j := by
  refine (lift_jet _ _ _ _ _).trans ?_
  exact hj.extend_apply _ _ j

theorem toPolynomial_other {i : ι} {p : Fin H → ℕ} (h : ∀ j, x j ≠ (i, p)) :
    toPolynomial hx (jet odd i p) = 0 := by
  refine (lift_jet _ _ _ _ _).trans ?_
  exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h j hj

include hx in
/-- Even jets commute. -/
theorem jets_commute (i j : γ) : jets odd x i * jets odd x j = jets odd x j * jets odd x i := by
  have h := commute odd (x i).1 (x j).1 (x i).2 (x j).2
  rwa [exchange, ite_eq_right (by simp [hx]), one_smul] at h

/-- A polynomial in different even jets is determined by its value. -/
theorem toPolynomial_central (hj : Function.Injective x) (w : MvPolynomial γ ℂ) :
    toPolynomial hx (centralEval (jets odd x) (jets_commute hx) w) = w := by
  have h : (toPolynomial hx).comp (centralEval (jets odd x) (jets_commute hx)) = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun j => by
      rw [AlgHom.comp_apply, centralEval_X, toPolynomial_jet hx hj, AlgHom.id_apply]
  exact DFunLike.congr_fun h w

/-- Different polynomials in different even jets are different operators. -/
theorem centralEval_injective (hj : Function.Injective x) :
    Function.Injective (centralEval (jets odd x) (jets_commute hx)) :=
  Function.LeftInverse.injective (toPolynomial_central hx hj)

end Evaluate

/-- The left derivative in a jet annihilates the polynomials in other jets. -/
theorem partialJet_adjoin {i : ι} {p : Fin H → ℕ} {S : Set (Jet ι H)} (h : (i, p) ∉ S)
    {y : Alg odd H} (hy : y ∈ Algebra.adjoin ℂ {y | ∃ c ∈ S, jet odd c.1 c.2 = y}) :
    Operator.partialJet odd i p y = 0 := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    rw [partialJet_jet, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h hc
  | algebraMap z => exact partialJet_scalar _ _ _ _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | mul y z _ _ hy hz => rw [partialJet_mul, hy, hz, zero_mul, mul_zero, add_zero]

/-- A polynomial in even jets does not contain another jet. -/
theorem partialJet_central {x : γ → Jet ι H} (hx : ∀ j, odd (x j).1 = false) {i : ι}
    {p : Fin H → ℕ} (h : ∀ j, x j ≠ (i, p)) (w : MvPolynomial γ ℂ) :
    Operator.partialJet odd i p (centralEval (jets odd x) (jets_commute hx) w) = 0 := by
  refine partialJet_adjoin (S := Set.range x) (fun ⟨j, hj⟩ => h j hj)
    (Algebra.adjoin_mono ?_ (centralEval_mem _ _ w))
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, rfl⟩

section Quadratic

variable {g : I → Jet ι H} (hg : ∀ i, odd (g i).1 = true) (hi : Function.Injective g)
  {c : I → ℂ} {u : I → Alg odd H} (hu : ∀ i, u i = c i • jets odd g i)

include hi hu in
theorem partialJet_letter (i j : I) :
    Operator.partialJet odd (g i).1 (g i).2 (u j) = if j = i then algebraMap ℂ _ (c i) else 0 := by
  rw [hu, jets, map_smul, partialJet_jet]
  by_cases h : j = i
  · simp [h, Algebra.algebraMap_eq_smul_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hi (Prod.ext h'.1 h'.2)), smul_zero]

variable [Fintype I]

include hg hi hu

/-- The left derivative of a quadratic expression in odd jets. -/
theorem partialJet_bilin (k : I → I → ℂ) (i : I) :
    Operator.partialJet odd (g i).1 (g i).2 (bilin k u u) =
      c i • ∑ j, (k i j - k j i) • u j := by
  have h (j : I) : twist odd (odd (g i).1).toNat (u j) = -u j := by
    rw [hu, map_smul, twist_homogeneous _ (homogeneous_jet odd _ _), hg, hg]
    simp
  simp only [bilin, map_sum, map_smul, partialJet_mul, partialJet_letter hi hu, h, ite_mul,
    zero_mul, mul_ite, mul_zero, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, ← Algebra.commutes,
    ← Algebra.smul_def, smul_neg, Finset.sum_neg_distrib, smul_comm (c i)]
  exact (sub_eq_add_neg _ _).symm

/-- **The coefficients of a quadratic expression in odd jets.** Let `u_i` be nonzero multiples of
different odd jets and `x_j` different even jets. Then `∑ k_ij u_i u_j + ∑ u_i P_i(x) + Q(x)` is
zero if and only if `k` is symmetric and the polynomials `P_i` and `Q` are zero. -/
theorem quadratic_zero_iff (h0 : ∀ i, c i ≠ 0) {x : γ → Jet ι H} (hx : ∀ j, odd (x j).1 = false)
    (hj : Function.Injective x) (k : I → I → ℂ) (P : I → MvPolynomial γ ℂ)
    (Q : MvPolynomial γ ℂ) : bilin k u u +
      ∑ i, u i * centralEval (jets odd x) (jets_commute hx) (P i) +
        centralEval (jets odd x) (jets_commute hx) Q = 0 ↔
      (∀ i j, k i j = k j i) ∧ (∀ i, P i = 0) ∧ Q = 0 := by
  have hgx (i : I) : g i ∉ Set.range x := by
    rintro ⟨j, h⟩
    have h1 := hx j
    rw [h, hg] at h1
    exact absurd h1 (by decide)
  have hz (i : I) : toPolynomial hx (u i) = 0 := by
    rw [hu, map_smul, toPolynomial_other hx fun j hj => hgx i ⟨j, hj⟩, smul_zero]
  have hp (i : I) (w : MvPolynomial γ ℂ) : Operator.partialJet odd (g i).1 (g i).2
      (centralEval (jets odd x) (jets_commute hx) w) = 0 :=
    partialJet_central hx (fun j h => hgx i ⟨j, h⟩) w
  constructor
  · intro h
    have hQ : Q = 0 := by
      have h1 := congrArg (toPolynomial hx) h
      simpa only [bilin, map_add, map_sum, map_smul, map_mul, hz, zero_mul, smul_zero,
        Finset.sum_const_zero, zero_add, toPolynomial_central hx hj, map_zero] using h1
    have h1 (i : I) : ∑ j, (k i j - k j i) • u j +
        centralEval (jets odd x) (jets_commute hx) (P i) = 0 := by
      have h2 := congrArg (Operator.partialJet odd (g i).1 (g i).2) h
      simp only [map_add, map_sum, map_zero, partialJet_bilin hg hi hu, partialJet_mul,
        partialJet_letter hi hu, hp, mul_zero, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, ← Algebra.smul_def, ← smul_add] at h2
      exact (smul_eq_zero.mp h2).resolve_left (h0 i)
    refine ⟨fun i j => ?_, fun i => ?_, hQ⟩
    · have h2 := congrArg (fun y => constant odd H (Operator.partialJet odd (g j).1 (g j).2 y))
        (h1 i)
      simp only [map_add, map_sum, map_smul, map_zero, partialJet_letter hi hu, hp, add_zero,
        smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AlgHom.commutes,
        smul_eq_mul] at h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (h0 j))
    · have h2 := congrArg (toPolynomial hx) (h1 i)
      simpa only [map_add, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero, zero_add,
        toPolynomial_central hx hj, map_zero] using h2
  · rintro ⟨hk, hP, hQ⟩
    have h1 : bilin k u u = 0 := by
      have h2 (i j : I) : u i * u j = (-1 : ℂ) • (u j * u i) := by
        rw [hu, hu]
        exact anticommute ((homogeneous_jet odd _ _).congr (by rw [hg]; rfl) |>.smul _)
          ((homogeneous_jet odd _ _).congr (by rw [hg]; rfl) |>.smul _)
      have h3 := bilin_swap k h2
      rw [show (fun i j => k j i) = k from funext fun i => funext fun j => hk j i] at h3
      linear_combination (norm := module) (2⁻¹ : ℂ) • h3
    simp only [h1, hP, hQ, map_zero, mul_zero, Finset.sum_const_zero, add_zero]

end Quadratic

end Coefficients

section Classes

variable {ι γ I : Type} {H T : ℕ}

/-- The algebra map which keeps the letters without derivatives and annihilates all other jets. -/
def underived (odd : ι → Bool) (H : ℕ) : Alg odd H →ₐ[ℂ] Alg odd H :=
  Operator.lift odd (fun i p => if p = 0 then jet odd i 0 else 0) fun i j p q => by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · rw [ite_eq_left hp, ite_eq_left hq, commute]
      · rw [ite_eq_right hq, mul_zero, zero_mul, smul_zero]
    · rw [ite_eq_right hp, mul_zero, zero_mul, smul_zero]

theorem underived_jet (odd : ι → Bool) (i : ι) (p : Fin H → ℕ) :
    underived odd H (jet odd i p) = if p = 0 then jet odd i 0 else 0 := lift_jet _ _ _ _ _

/-- An operator without derivatives and without constant term is a total derivative, up to a
constant, only if it is zero. -/
theorem class_underived (G : PairingData ι H T) {x : Alg G.odd H} (hx : underived G.odd H x = x)
    (h0 : constant G.odd H x = 0) : G.localClass x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h1 := Detection.map_class_zero G (underived G.odd H) (Detection.map_derivative _
    fun i p hp => (underived_jet G.odd i p).trans (ite_eq_right hp)) h
  rwa [hx, h0, map_zero] at h1

variable [Fintype I] (G : PairingData ι H T) {g : I → ι} (hg : ∀ i, G.odd (g i) = true)
  (hi : Function.Injective g) {x : γ → ι} (hx : ∀ j, G.odd (x j) = false)
  (hj : Function.Injective x)

include hg hi hj in
/-- Let `g_i` be different odd letters and `x_j` different even letters. The operator
`∑ k_ij g_i g_j + ∑ g_i P_i(x)` is a total derivative, up to a constant, if and only if `k` is
symmetric and the polynomials `P_i` are zero. -/
theorem class_quadratic_zero_iff (k : I → I → ℂ) (P : I → MvPolynomial γ ℂ) :
    G.localClass (bilin k (fun i => jet G.odd (g i) 0) (fun i => jet G.odd (g i) 0) +
      ∑ i, jet G.odd (g i) 0 * centralEval (fun j => jet G.odd (x j) 0)
        (jets_commute (x := fun j => (x j, 0)) hx) (P i)) = 0 ↔
      (∀ i j, k i j = k j i) ∧ ∀ i, P i = 0 := by
  have h1 (i : ι) : underived G.odd H (jet G.odd i 0) = jet G.odd i 0 :=
    (underived_jet G.odd i 0).trans (ite_eq_left rfl)
  have h2 (w : MvPolynomial γ ℂ) : underived G.odd H (centralEval (fun j => jet G.odd (x j) 0)
      (jets_commute (x := fun j => (x j, 0)) hx) w) = centralEval (fun j => jet G.odd (x j) 0)
        (jets_commute (x := fun j => (x j, 0)) hx) w := fixed_centralEval _ _ _ (fun j => h1 _) w
  refine (class_underived G ?_ ?_).trans ?_
  · simp only [bilin, map_add, map_sum, map_smul, map_mul, h1, h2]
  · simp only [bilin, map_add, map_sum, map_smul, map_mul, constant_jet, zero_mul, smul_zero,
      Finset.sum_const_zero, add_zero]
  · have h3 := quadratic_zero_iff (g := fun i => (g i, (0 : Fin H → ℕ))) hg
      (fun i j h => hi (Prod.ext_iff.mp h).1) (c := fun _ => 1) (fun i => (one_smul ℂ _).symm)
      (fun _ => one_ne_zero) (x := fun j => (x j, 0)) hx
      (fun i j h => hj (Prod.ext_iff.mp h).1) k P 0
    rw [map_zero, add_zero, and_iff_left_of_imp (a := ∀ i, P i = 0)
      (b := (0 : MvPolynomial γ ℂ) = 0) (fun _ => rfl)] at h3
    exact h3

omit hx hj in
include hg hi in
/-- A sum `∑ k_ij g_i g_j` over different odd letters is a total derivative, up to a constant, if
and only if `k` is symmetric. -/
theorem class_bilin_zero_iff (k : I → I → ℂ) : G.localClass
    (bilin k (fun i => jet G.odd (g i) 0) fun i => jet G.odd (g i) 0) = 0 ↔
      ∀ i j, k i j = k j i := by
  simpa using class_quadratic_zero_iff G hg hi (x := (Empty.elim : Empty → ι)) (fun j => j.elim)
    (fun j => j.elim) k 0

include hg hi hj in
/-- A sum `∑ g_i P_i(x)` over different odd letters `g_i`, with polynomials `P_i` in different even
letters `x_j`, is a total derivative, up to a constant, if and only if the polynomials are zero. -/
theorem class_linear_zero_iff (P : I → MvPolynomial γ ℂ) : G.localClass
    (∑ i, jet G.odd (g i) 0 * centralEval (fun j => jet G.odd (x j) 0)
      (jets_commute (x := fun j => (x j, 0)) hx) (P i)) = 0 ↔ ∀ i, P i = 0 := by
  simpa [bilin] using class_quadratic_zero_iff G hg hi hx hj 0 P

end Classes

section Odd

variable {ι α : Type} [Fintype α] {H T : ℕ} (G : PairingData ι H T) {c : α → ι}
  (hi : Function.Injective c) (ho : ∀ a, G.odd (c a) = true)

include hi ho

/-- The derivative in an odd letter `c^a` of a sum with the letters `c^q` in front. -/
theorem partial_odd (a : α) (m : Fin H → ℕ) (y : α → Alg G.odd H) :
    Operator.partialJet G.odd (c a) m (∑ q, jet G.odd (c q) 0 * y q) =
      (if m = 0 then y a else 0) -
        ∑ q, jet G.odd (c q) 0 * Operator.partialJet G.odd (c a) m (y q) := by
  have h1 (q : α) : Operator.partialJet G.odd (c a) m (jet G.odd (c q) 0 * y q) =
      (if q = a then (if m = 0 then y q else 0) else 0) -
        jet G.odd (c q) 0 * Operator.partialJet G.odd (c a) m (y q) := by
    have h2 : twist G.odd (G.odd (c a)).toNat (jet G.odd (c q) (0 : Fin H → ℕ)) =
        -jet G.odd (c q) 0 := by
      rw [twist_homogeneous _ (homogeneous_jet G.odd (c q) 0), ho, ho]
      simp
    rw [partialJet_mul, partialJet_jet, h2, neg_mul, ← sub_eq_add_neg]
    congr 1
    by_cases hq : q = a
    · by_cases hm : m = 0 <;> simp [hq, hm, Ne.symm]
    · rw [ite_eq_right fun h => hq (hi h.1), ite_eq_right hq, zero_mul]
  simp only [map_sum, h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A sum `∑ k_pqr c^p c^q c^r` is a total derivative, up to a constant, only if the
antisymmetrization of `k` is zero. -/
theorem cubic_class {k : α → α → α → ℂ}
    (h : G.localClass (trilin k (fun p => jet G.odd (c p) 0) (fun q => jet G.odd (c q) 0)
      fun r => jet G.odd (c r) 0) = 0) (p q r : α) :
    k p q r + k q r p + k r p q = k q p r + k p r q + k r q p := by
  have h0 : trilin k (fun p => jet G.odd (c p) 0) (fun q => jet G.odd (c q) 0)
      (fun r => jet G.odd (c r) (0 : Fin H → ℕ)) = ∑ p, jet G.odd (c p) 0 *
        ∑ q, jet G.odd (c q) 0 * ∑ r, jet G.odd (c r) 0 * algebraMap ℂ _ (k p q r) := by
    simp only [trilin, Finset.mul_sum, ← Algebra.commutes (R := ℂ), ← Algebra.smul_def,
      mul_smul_comm, mul_assoc]
  have h1 (a : α) (m : Fin H → ℕ) : Operator.partialJet G.odd (c a) m
      (trilin k (fun p => jet G.odd (c p) 0) (fun q => jet G.odd (c q) 0)
        fun r => jet G.odd (c r) 0) = if m = 0 then ∑ q, jet G.odd (c q) 0 *
          ∑ r, jet G.odd (c r) 0 * algebraMap ℂ _ (k a q r - k q a r + k q r a) else 0 := by
    simp only [h0, partial_odd G hi ho, partialJet_scalar, mul_zero, Finset.sum_const_zero,
      sub_zero]
    split_ifs
    · simp only [map_sub, map_add, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel
    · simp
  have h2 := G.euler_class (c p) h
  rw [euler_partial _ _ _ fun m hm => by rw [h1, ite_eq_right hm], h1, ite_eq_left rfl] at h2
  have h3 := congrArg (Operator.partialJet G.odd (c r) 0 ∘ Operator.partialJet G.odd (c q) 0) h2
  simp only [Function.comp_apply, partial_odd G hi ho, partialJet_scalar, mul_zero,
    Finset.sum_const_zero, sub_zero, ↓reduceIte, map_zero, map_sub] at h3
  have h4 := congrArg (constant G.odd H) h3
  simp only [map_sub, map_add, AlgHom.commutes, map_zero] at h4
  linear_combination h4

end Odd

end HTProof.Pairing.Examples.Coefficients
end

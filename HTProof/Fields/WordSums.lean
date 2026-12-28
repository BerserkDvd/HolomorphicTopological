module

public import HTProof.Fields.TreeWord
public import HTProof.Fields.VariationalDerivative

/-!
# Variational derivatives and sums of words

Layer F of `SPEC.md`, statement F2. A graded derivation of a word of jets is the signed sum of the
words in which one letter is moved to the front and replaced by its value (`derivation_front`).
Hence the variational derivative

  `E_a F = ∑_p (-∂)^p (∂F / ∂(∂^p φ^a))`

with left derivatives (`euler`, a finite sum) is on a word the signed sum over the letters `φ^a`
of the integrated words without this letter (`euler_word`). Every homogeneous element of the span
of some words is a finite linear combination of such words of the same parity (`exists_words`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul
open scoped Classical

variable {H T n : ℕ}

theorem oddBefore_zero (o : Fin (n + 1) → Bool) : oddBefore o 0 = 0 := by
  simp [oddBefore]

theorem oddBefore_succ (o : Fin (n + 1) → Bool) (i : Fin n) :
    oddBefore o i.succ = (o 0).toNat + oddBefore (o ∘ Fin.succ) i := by
  simp [oddBefore, Fin.sum_univ_succ, Fin.succ_lt_succ_iff]

theorem oddTotal_succ (o : Fin (n + 1) → Bool) :
    oddTotal o = (o 0).toNat + oddTotal (o ∘ Fin.succ) := by
  simp [oddTotal, Fin.sum_univ_succ]

theorem oddTotal_succAbove (o : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    oddTotal o = (o i).toNat + oddTotal (o ∘ i.succAbove) := by
  simp [oddTotal, Fin.sum_univ_succAbove _ i]

namespace Operator

variable {ι : Type} (odd : ι → Bool)

theorem product_succ (a : Fin (n + 1) → ι) (p : Fin (n + 1) → Fin H → ℕ) :
    product odd a p = jet odd (a 0) (p 0) * product odd (a ∘ Fin.succ) (p ∘ Fin.succ) := rfl

theorem homogeneous_word (a : Fin n → ι) (p : Fin n → Fin H → ℕ) :
    Homogeneous odd (oddTotal (odd ∘ a)) (product odd a p) := by
  induction n with
  | zero =>
    have h := homogeneous_scalar (H := H) odd 1
    rw [map_one] at h
    exact h
  | succ n ih =>
    rw [oddTotal_succ, product_succ]
    exact (homogeneous_jet odd (a 0) (p 0)).mul (ih _ _)

/-- A graded derivation of a word, with the value of the letter in front. -/
theorem derivation_front (k : ℕ) (V : ι → (Fin H → ℕ) → Alg odd H)
    (hV : ∀ i p, Homogeneous odd ((odd i).toNat + k) (V i p)) (a : Fin (n + 1) → ι)
    (p : Fin (n + 1) → Fin H → ℕ) :
    derivation odd k V hV (product odd a p) = ∑ j,
      (-1 : ℂ) ^ ((odd (a j)).toNat * oddBefore (odd ∘ a) j) •
        (V (a j) (p j) * product odd (a ∘ j.succAbove) (p ∘ j.succAbove)) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one, oddBefore_zero, mul_zero, pow_zero, one_smul, product_succ]
    have h1 : product odd (a ∘ Fin.succ) (p ∘ Fin.succ) = algebraMap ℂ (Alg odd H) 1 :=
      (map_one _).symm
    have h2 : product odd (a ∘ (0 : Fin 1).succAbove) (p ∘ (0 : Fin 1).succAbove) = 1 := rfl
    rw [h1, derivation_mul, derivation_scalar, mul_zero, add_zero, derivation_jet, map_one, h2]
  | succ n ih =>
    rw [Fin.sum_univ_succ, oddBefore_zero, mul_zero, pow_zero, one_smul, product_succ,
      derivation_mul, derivation_jet, ih, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    have h0 : product odd (a ∘ j.succ.succAbove) (p ∘ j.succ.succAbove) =
        jet odd (a 0) (p 0) * product odd ((a ∘ Fin.succ) ∘ j.succAbove)
          ((p ∘ Fin.succ) ∘ j.succAbove) := by
      rw [product_succ]
      have hs (r : Fin n) : j.succ.succAbove r.succ = (j.succAbove r).succ :=
        Fin.succ_succAbove_succ j r
      simp only [Function.comp_def, hs, Fin.succ_succAbove_zero]
    have hc := homogeneous_commute (homogeneous_jet odd (a 0) (p 0)) (hV (a j.succ) (p j.succ))
    rw [h0, twist_homogeneous k (homogeneous_jet odd (a 0) (p 0)), smul_mul_smul_comm,
      ← mul_assoc, ← mul_assoc]
    simp only [Function.comp_apply]
    rw [hc, smul_mul_assoc, smul_smul, ← pow_add, ← pow_add]
    congr 1
    rw [show odd ∘ a ∘ Fin.succ = (odd ∘ a) ∘ Fin.succ from rfl, oddBefore_succ,
      Function.comp_apply,
      show k * (odd (a 0)).toNat + (odd (a j.succ)).toNat * oddBefore ((odd ∘ a) ∘ Fin.succ) j +
        (odd (a 0)).toNat * ((odd (a j.succ)).toNat + k) =
        2 * (k * (odd (a 0)).toNat) + (odd (a j.succ)).toNat * ((odd (a 0)).toNat +
          oddBefore ((odd ∘ a) ∘ Fin.succ) j) by ring,
      pow_add, pow_mul _ 2, neg_one_sq, one_pow, one_mul]

section Euler

/-- The variational derivative of a word. -/
theorem euler_word (e : ι) (a : Fin (n + 1) → ι) (p : Fin (n + 1) → Fin H → ℕ) :
    euler odd e (product odd a p) = ∑ j, if a j = e then
      (-1 : ℂ) ^ ((odd (a j)).toNat * oddBefore (odd ∘ a) j + ∑ c, p j c) •
        iterD odd (p j) (product odd (a ∘ j.succAbove) (p ∘ j.succAbove)) else 0 := by
  have h (q : Fin H → ℕ) : (-1 : ℂ) ^ (∑ c, q c) • iterD odd q (partialJet odd e q
      (product odd a p)) = ∑ j, if q = p j then (if a j = e then
        (-1 : ℂ) ^ ((odd (a j)).toNat * oddBefore (odd ∘ a) j + ∑ c, p j c) •
          iterD odd (p j) (product odd (a ∘ j.succAbove) (p ∘ j.succAbove)) else 0) else 0 := by
    rw [partialJet, derivation_front, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    by_cases hq : q = p j
    · subst hq
      by_cases he : a j = e
      · simp only [he, and_self, ↓reduceIte, one_mul, smul_smul, ← pow_add]
        rw [add_comm]
      · simp only [he, false_and, ↓reduceIte, zero_mul, map_zero, smul_zero]
    · rw [ite_eq_right hq, ite_eq_right fun h' => hq h'.2.symm, zero_mul, map_zero, smul_zero,
        smul_zero]
  rw [euler_apply]
  simp only [h]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_single _ (p j) fun q hq => ite_eq_right hq, ite_eq_left rfl]
  · intro j _
    refine (Set.finite_singleton (p j)).subset fun q hq => ?_
    by_contra h'
    exact hq (ite_eq_right h')

end Euler

/-- The span of the words whose labels satisfy a condition. -/
def wordSpan (C : (n : ℕ) → (Fin n → ι) → Prop) : Submodule ℂ (Alg odd H) :=
  Submodule.span ℂ {y | ∃ (n : ℕ) (a : Fin n → ι) (p : Fin n → Fin H → ℕ),
    C n a ∧ product odd a p = y}

/-- A finite linear combination of words of one parity, with a condition on the labels. -/
structure Words (H k : ℕ) (C : (n : ℕ) → (Fin n → ι) → Prop) where
  index : Type
  finite : Fintype index
  len : index → ℕ
  label : ∀ i, Fin (len i) → ι
  order : ∀ i, Fin (len i) → Fin H → ℕ
  coeff : index → ℂ
  parity : ∀ i, (-1 : ℂ) ^ oddTotal (odd ∘ label i) = (-1) ^ k
  good : ∀ i, C (len i) (label i)

namespace Words

variable {odd}
variable {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop}

instance (w : Words odd H k C) : Fintype w.index := w.finite

/-- The element of the operator algebra. -/
def value (w : Words odd H k C) : Alg odd H :=
  ∑ i, w.coeff i • product odd (w.label i) (w.order i)

end Words

/-- Every homogeneous element of the span of some words is a finite linear combination of words
of this kind and of the same parity. -/
theorem exists_words {k : ℕ} {C : (n : ℕ) → (Fin n → ι) → Prop} {x : Alg odd H}
    (hx : x ∈ wordSpan odd C) (hk : Homogeneous odd k x) : ∃ w : Words odd H k C, w.value = x := by
  let good : Set (Alg odd H) := {y | ∃ (n : ℕ) (a : Fin n → ι) (p : Fin n → Fin H → ℕ),
    C n a ∧ product odd a p = y}
  let π : Alg odd H →ₗ[ℂ] Alg odd H :=
    (2 : ℂ)⁻¹ • (LinearMap.id + (-1 : ℂ) ^ k • (reflectFields odd H).toLinearMap)
  have hπ {l : ℕ} {y : Alg odd H} (hy : Homogeneous odd l y) :
      π y = if (-1 : ℂ) ^ l = (-1) ^ k then y else 0 := by
    change (2 : ℂ)⁻¹ • (y + (-1 : ℂ) ^ k • reflectFields odd H y) = _
    rw [hy, smul_smul]
    rcases neg_one_pow_eq_or ℂ l with h | h <;> rcases neg_one_pow_eq_or ℂ k with h' | h' <;>
      simp only [h, h', mul_one, mul_neg, neg_neg, one_smul, neg_smul, ↓reduceIte]
    · rw [← two_smul ℂ y, smul_smul]
      norm_num
    · norm_num
    · norm_num
    · rw [← two_smul ℂ y, smul_smul]
      norm_num
  have hx' : π x = x := by rw [hπ hk, ite_eq_left rfl]
  obtain ⟨c, hcx⟩ := (Finsupp.mem_span_iff_linearCombination ℂ good x).mp hx
  choose n a p hs hp using fun y : good => y.prop
  let I := {y : c.support // (-1 : ℂ) ^ oddTotal (odd ∘ a y.val) = (-1) ^ k}
  refine ⟨⟨I, inferInstance, fun i => n i.val.val, fun i => a i.val.val, fun i => p i.val.val,
    fun i => c i.val.val, fun i => i.prop, fun i => hs i.val.val⟩, ?_⟩
  change ∑ i : I, c i.val.val • product odd (a i.val.val) (p i.val.val) = x
  rw [← hx', ← hcx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    ← Finset.sum_coe_sort c.support]
  have he (y : c.support) : π (c y.val • (y.val : Alg odd H)) =
      if (-1 : ℂ) ^ oddTotal (odd ∘ a y.val) = (-1) ^ k then
        c y.val • product odd (a y.val) (p y.val) else 0 := by
    have h := hπ (homogeneous_word odd (a y.val) (p y.val))
    rw [map_smul]
    conv_lhs => rw [← hp y.val]
    rw [h]
    split_ifs <;> simp
  simp only [he]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun y => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y)])
    fun y : c.support => c y.val • product odd (a y.val) (p y.val)).symm

theorem wordSpan_mono {C C' : (n : ℕ) → (Fin n → ι) → Prop} (h : ∀ n a, C n a → C' n a) :
    wordSpan (H := H) odd C ≤ wordSpan odd C' :=
  Submodule.span_mono (by rintro _ ⟨n, a, p, hC, rfl⟩; exact ⟨n, a, p, h n a hC, rfl⟩)

/-- A letter in front of a sum of words. -/
theorem jet_mul_wordSpan {C C' : (n : ℕ) → (Fin n → ι) → Prop} (i : ι) (p : Fin H → ℕ)
    (h : ∀ n (a : Fin n → ι), C n a → C' (n + 1) (Fin.cons i a)) {x : Alg odd H}
    (hx : x ∈ wordSpan odd C) : jet odd i p * x ∈ wordSpan odd C' := by
  have hs : wordSpan odd C ≤ (wordSpan odd C').comap (LinearMap.mulLeft ℂ (jet odd i p)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, a, q, hC, rfl⟩
    exact Submodule.subset_span ⟨n + 1, Fin.cons i a, Fin.cons p q, h n a hC, rfl⟩
  exact hs hx

/-- Words with labels in a set span the subalgebra generated by the jets of these fields. -/
theorem adjoin_wordSpan (S : Set ι) {x : Alg odd H}
    (hx : x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ S, ∃ p, jet odd i p = y}) :
    x ∈ wordSpan odd fun _ a => ∀ r, a r ∈ S := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  refine Submodule.span_mono ?_ hx
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, p, rfl⟩ := hy
    exact ⟨1, fun _ => i, fun _ => p, fun _ => hi, mul_one _⟩
  | one => exact ⟨0, Fin.elim0, Fin.elim0, fun r => r.elim0, rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨n, a, p, hs, rfl⟩ := hy
    obtain ⟨m, b, q, ht, rfl⟩ := hz
    refine ⟨n + m, Fin.append a b, Fin.append p q, fun r => ?_, ?_⟩
    · induction r using Fin.addCases with
      | left r => simpa using hs r
      | right r => simpa using ht r
    · rw [product, orderedProduct_append]
      simp only [Fin.append_left, Fin.append_right]
      rfl

theorem adjoin_jets (x : Alg odd H) :
    x ∈ Algebra.adjoin ℂ {y | ∃ i ∈ Set.univ, ∃ p, jet odd i p = y} := by
  induction x using induction odd with
  | c z => exact Subalgebra.algebraMap_mem _ z
  | j i p => exact Algebra.subset_adjoin ⟨i, trivial, p, rfl⟩
  | mul x y hx hy => exact Subalgebra.mul_mem _ hx hy
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

/-- The words span the operator algebra. -/
theorem mem_wordSpan (x : Alg odd H) : x ∈ wordSpan odd fun _ _ => True := by
  refine Submodule.span_mono ?_ (adjoin_wordSpan odd Set.univ (adjoin_jets odd x))
  rintro _ ⟨n, a, p, -, rfl⟩
  exact ⟨n, a, p, trivial, rfl⟩

end Operator

end HTProof.Pairing
end

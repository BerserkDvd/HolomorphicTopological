module

public import HTProof.Strings.Algebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.List.Prime
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.Linarith

/-!
# The monomials in cyclic words are a basis

For section 8 of `SPEC.md`. A product of words (`wordProduct`) depends, up to a sign, only on
the cyclic words which are its factors, without their order (`content`, `wordProduct_content`). Some of
these products vanish, for example the square of an odd variable. The products which do not vanish, one for
every content, are a basis of the algebra of cyclic words (`wordBasis`). So the coefficients of an element
are defined up to a sign, and their absolute values are defined.

For the independence let a number `t c` be given for every cyclic word `c`. There is an endomorphism of the
algebra which multiplies every word by its number (`rescale`). The products of words are eigenvectors, and
for suitable `t` products with different contents have different eigenvalues.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open scoped Classical

variable {I : Type} (odd : I → Bool)

/-! ## Products of words -/

/-- The product of the variables of the words in a list. -/
def wordProduct (L : List (List I)) : Str odd := (L.map (word odd)).prod

/-- The cyclic words in a list of words, without their order. -/
def content (L : List (List I)) : Multiset (Cycle I) := (L.map Cycle.ofList : List (Cycle I))

@[simp] theorem wordProduct_nil : wordProduct odd [] = 1 := rfl

@[simp] theorem wordProduct_cons (w : List I) (L : List (List I)) :
    wordProduct odd (w :: L) = word odd w * wordProduct odd L := by
  rw [wordProduct, List.map_cons, List.prod_cons, wordProduct]

@[simp] theorem content_nil : content ([] : List (List I)) = 0 := rfl

@[simp] theorem content_cons (w : List I) (L : List (List I)) :
    content (w :: L) = (w : Cycle I) ::ₘ content L := rfl

variable {odd}

/-- The two elements are equal up to a sign. -/
def SameUpToSign (x y : Str odd) : Prop := y = x ∨ y = -x

namespace SameUpToSign

variable {x y z x' y' : Str odd}

theorem refl (x : Str odd) : SameUpToSign x x := .inl rfl

theorem trans (h : SameUpToSign x y) (h' : SameUpToSign y z) : SameUpToSign x z := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (neg_neg x)

theorem mul (h : SameUpToSign x y) (h' : SameUpToSign x' y') : SameUpToSign (x * x') (y * y') := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact .inl rfl
  · exact .inr (mul_neg _ _)
  · exact .inr (neg_mul _ _)
  · exact .inl (neg_mul_neg _ _)

theorem sign (k : ℕ) (x : Str odd) : SameUpToSign ((-1 : ℂ) ^ k • x) x := by
  rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h]
  · exact .inl (one_smul ℂ x).symm
  · exact .inr (by rw [neg_one_smul, neg_neg])

end SameUpToSign

/-- A rotation changes the variable of a word at most by a sign. -/
theorem word_rotated {w w' : List I} (h : w ~r w') : SameUpToSign (word odd w) (word odd w') := by
  obtain ⟨n, rfl⟩ := h
  have h₁ := (word_cyclic odd).append (w.take (n % w.length)) (w.drop (n % w.length))
  rw [List.take_append_drop] at h₁
  rw [List.rotate_eq_drop_append_take_mod, h₁]
  exact .sign _ _

/-- Another order of the factors changes the product at most by a sign. -/
theorem wordProduct_perm {L L' : List (List I)} (h : L.Perm L') :
    SameUpToSign (wordProduct odd L) (wordProduct odd L') := by
  induction h with
  | nil => exact .refl _
  | cons w _ ih =>
    rw [wordProduct_cons, wordProduct_cons]
    exact (SameUpToSign.refl _).mul ih
  | swap u v L =>
    simp only [wordProduct_cons, ← mul_assoc]
    rw [word_comm]
    exact (SameUpToSign.sign _ _).mul (.refl _)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- **A product of words depends only on the cyclic words which are its factors, up to a sign.** -/
theorem wordProduct_content {L L' : List (List I)} (h : content L = content L') :
    SameUpToSign (wordProduct odd L) (wordProduct odd L') := by
  induction L generalizing L' with
  | nil =>
    have h₁ : L' = [] := by
      have h₂ := congrArg Multiset.card h
      simpa [content] using h₂.symm
    rw [h₁]
    exact .refl _
  | cons w L ih =>
    have h₁ : (w : Cycle I) ∈ content L' := by
      rw [← h, content_cons]
      exact Multiset.mem_cons_self _ _
    obtain ⟨w', hw, he⟩ := List.mem_map.mp (Multiset.mem_coe.mp h₁)
    have hp : L'.Perm (w' :: L'.erase w') := List.perm_cons_erase hw
    have h₂ : content L' = (w : Cycle I) ::ₘ content (L'.erase w') := by
      rw [← he]
      exact Multiset.coe_eq_coe.mpr (hp.map _)
    have h₃ := ih ((Multiset.cons_inj_right _).mp (h.trans h₂))
    refine SameUpToSign.trans ?_ (wordProduct_perm hp.symm)
    rw [wordProduct_cons, wordProduct_cons]
    exact (word_rotated (Cycle.coe_eq_coe.mp he.symm)).mul h₃

/-! ## Independence -/

section Independence

variable (odd) (t : Cycle I → ℂ)

/-- The endomorphism which multiplies every cyclic word by a number. -/
def rescale : Str odd →ₐ[ℂ] Str odd :=
  lift odd (fun w => t w • word odd w)
    (fun u v => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, word_comm, smul_comm (_ * _), mul_comm (t u)])
    (isCyclic_iff.mpr fun i u => by
      have h : ((i :: u : List I) : Cycle I) = ((u ++ [i] : List I) : Cycle I) :=
        Cycle.coe_eq_coe.mpr ⟨1, by simp⟩
      rw [h, isCyclic_iff.mp (word_cyclic odd), smul_comm])

/-- The products of words are eigenvectors. -/
theorem rescale_wordProduct (L : List (List I)) : rescale odd t (wordProduct odd L) =
    ((content L).map t).prod • wordProduct odd L := by
  induction L with
  | nil => rw [wordProduct_nil, map_one, content_nil, Multiset.map_zero, Multiset.prod_zero, one_smul]
  | cons w L ih =>
    rw [wordProduct_cons, map_mul, ih, content_cons, Multiset.map_cons, Multiset.prod_cons]
    refine (congrArg (· * _) (lift_word odd _ _ _ w)).trans ?_
    rw [smul_mul_smul_comm]

omit t in
/-- There are numbers for the cyclic words such that the products for different contents are different. -/
theorem exists_separating (I : Type) [Countable I] :
    ∃ t : Cycle I → ℂ, Function.Injective fun m : Multiset (Cycle I) => (m.map t).prod := by
  have : Countable (Cycle I) := inferInstanceAs (Countable (Quotient _))
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Cycle I)
  let g : ℕ ↪ {p : ℕ // p.Prime} := Infinite.natEmbedding _
  let p (c : Cycle I) : ℕ := (g (f c)).1
  have hp : Function.Injective p := Subtype.val_injective.comp (g.injective.comp hf)
  refine ⟨fun c => (p c : ℂ), fun m m' h => ?_⟩
  have h₁ (m : Multiset (Cycle I)) : (m.map fun c => (p c : ℂ)).prod = ((m.map p).prod : ℕ) := by
    rw [Nat.cast_multiset_prod, Multiset.map_map]
    rfl
  dsimp only at h
  rw [h₁, h₁, Nat.cast_inj] at h
  refine Multiset.map_injective hp ?_
  have h₂ (m : Multiset (Cycle I)) : ∀ q ∈ (m.map p).toList, Prime q := fun q hq => by
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hq)
    exact (g (f c)).2.prime
  have h₃ := perm_of_prod_eq_prod (by rwa [Multiset.prod_toList, Multiset.prod_toList]) (h₂ m) (h₂ m')
  rw [← Multiset.coe_toList (m.map p), ← Multiset.coe_toList (m'.map p)]
  exact Multiset.coe_eq_coe.mpr h₃

omit t in
/-- **Products of words which do not vanish are independent** if their contents are different. -/
theorem wordProduct_independent [Countable I] {J : Type*} (L : J → List (List I))
    (hL : Function.Injective fun j => content (L j)) (h₀ : ∀ j, wordProduct odd (L j) ≠ 0) :
    LinearIndependent ℂ fun j => wordProduct odd (L j) := by
  obtain ⟨t, ht⟩ := exists_separating I
  refine Module.End.eigenvectors_linearIndependent' (rescale odd t).toLinearMap
    (fun j => ((content (L j)).map t).prod) (ht.comp hL) _ fun j => ⟨?_, h₀ j⟩
  exact Module.End.mem_eigenspace_iff.mpr (rescale_wordProduct odd t (L j))

end Independence

/-! ## The basis -/

variable (odd) in
/-- The contents of the products of words which do not vanish. -/
def Content : Type := {m : Multiset (Cycle I) // ∃ L, content L = m ∧ wordProduct odd L ≠ 0}

/-- A list of words with a given content. -/
def Content.rep (m : Content odd) : List (List I) := m.2.choose

theorem Content.content_rep (m : Content odd) : content m.rep = m.1 := m.2.choose_spec.1

theorem Content.rep_ne (m : Content odd) : wordProduct odd m.rep ≠ 0 := m.2.choose_spec.2

/-- Every product of words vanishes or is the product for its content, up to a sign. -/
theorem wordProduct_cases (L : List (List I)) : wordProduct odd L = 0 ∨
    ∃ m : Content odd, content L = m.1 ∧ SameUpToSign (wordProduct odd m.rep) (wordProduct odd L) := by
  by_cases h : wordProduct odd L = 0
  · exact .inl h
  · let m : Content odd := ⟨content L, L, rfl, h⟩
    exact .inr ⟨m, rfl, wordProduct_content m.content_rep⟩

theorem wordProduct_span : Submodule.span ℂ (Set.range fun m : Content odd => wordProduct odd m.rep) = ⊤ := by
  have h₁ (L : List (List I)) : wordProduct odd L ∈
      Submodule.span ℂ (Set.range fun m : Content odd => wordProduct odd m.rep) := by
    rcases wordProduct_cases (odd := odd) L with h | ⟨m, _, h | h⟩
    · rw [h]
      exact Submodule.zero_mem _
    · rw [h]
      exact Submodule.subset_span ⟨m, rfl⟩
    · rw [h]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨m, rfl⟩)
  have h₂ (x : Str odd) : x ∈ Submodule.span ℂ (Set.range (wordProduct odd)) := by
    induction x using str_induction with
    | scalar z =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | cons w x hx =>
      suffices h : Submodule.span ℂ (Set.range (wordProduct odd)) ≤
          (Submodule.span ℂ (Set.range (wordProduct odd))).comap (LinearMap.mulLeft ℂ (word odd w)) from h hx
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨L, rfl⟩
      exact Submodule.subset_span ⟨w :: L, wordProduct_cons odd w L⟩
  refine eq_top_iff.mpr fun x _ => ?_
  refine Submodule.span_le.mpr ?_ (h₂ x)
  rintro _ ⟨L, rfl⟩
  exact h₁ L

variable (odd) in
/-- **The products of words which do not vanish, one for every content, are a basis** of the algebra of
cyclic words. -/
def wordBasis [Countable I] : Module.Basis (Content odd) ℂ (Str odd) :=
  .mk (wordProduct_independent odd (fun m : Content odd => m.rep)
    (fun m m' h => Subtype.ext (by simpa only [Content.content_rep] using h)) Content.rep_ne)
      wordProduct_span.ge

theorem wordBasis_apply [Countable I] (m : Content odd) : wordBasis odd m = wordProduct odd m.rep :=
  Module.Basis.mk_apply _ _ m

/-! ## The sum of the absolute values of the coefficients -/

/-- The number of letters. -/
def letterCount (m : Multiset (Cycle I)) : ℕ := (m.map Cycle.length).sum

/-- The weight of a product of words: `ρ` for every empty word and `δ` for every letter. -/
def wordWeight (ρ δ : ℝ) (m : Multiset (Cycle I)) : ℝ := ρ ^ m.count Cycle.nil * δ ^ letterCount m

section Size

variable [Countable I] (ρ δ : ℝ)

/-- The sum of the absolute values of the coefficients, with the weights `wordWeight`. -/
def size (x : Str odd) : ℝ := ((wordBasis odd).repr x).sum fun m z => ‖z‖ * wordWeight ρ δ m.1

theorem size_eq {x : Str odd} {S : Finset (Content odd)} (h : ((wordBasis odd).repr x).support ⊆ S) :
    size ρ δ x = ∑ m ∈ S, ‖(wordBasis odd).repr x m‖ * wordWeight ρ δ m.1 :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ => by rw [norm_zero, zero_mul]

theorem size_zero : size ρ δ (0 : Str odd) = 0 := by
  rw [size, map_zero, Finsupp.sum_zero_index]

theorem size_smul (z : ℂ) (x : Str odd) : size ρ δ (z • x) = ‖z‖ * size ρ δ x := by
  have h : ((wordBasis odd).repr (z • x)).support ⊆ ((wordBasis odd).repr x).support := by
    rw [map_smul]
    exact Finsupp.support_smul
  rw [size_eq ρ δ h, size, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc]

theorem size_neg (x : Str odd) : size ρ δ (-x) = size ρ δ x := by
  rw [← neg_one_smul ℂ x, size_smul, norm_neg, norm_one, one_mul]

variable {ρ δ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
include hρ hδ

omit [Countable I] in
theorem wordWeight_nonneg (m : Multiset (Cycle I)) : 0 ≤ wordWeight ρ δ m :=
  mul_nonneg (pow_nonneg hρ _) (pow_nonneg hδ _)

theorem size_add_le (x y : Str odd) : size ρ δ (x + y) ≤ size ρ δ x + size ρ δ y := by
  let S := ((wordBasis odd).repr x).support ∪ ((wordBasis odd).repr y).support
  have h : ((wordBasis odd).repr (x + y)).support ⊆ S := by
    rw [map_add]
    exact Finsupp.support_add
  rw [size_eq ρ δ h, size_eq ρ δ (S := S) Finset.subset_union_left,
    size_eq ρ δ (S := S) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [map_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (wordWeight_nonneg hρ hδ _)

theorem size_sum_le {J : Type*} (s : Finset J) (f : J → Str odd) :
    size ρ δ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, size ρ δ (f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, size_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (size_add_le hρ hδ _ _).trans (by linarith)

/-- A product of words has at most the size which is its weight. -/
theorem size_wordProduct_le (L : List (List I)) :
    size ρ δ (wordProduct odd L) ≤ wordWeight ρ δ (content L) := by
  rcases wordProduct_cases (odd := odd) L with h | ⟨m, hm, h⟩
  · rw [h, size_zero]
    exact wordWeight_nonneg hρ hδ _
  · have h₁ : size ρ δ (wordProduct odd m.rep) = wordWeight ρ δ m.1 := by
      rw [size, ← wordBasis_apply, Module.Basis.repr_self, Finsupp.sum_single_index (by
        rw [norm_zero, zero_mul]), norm_one, one_mul]
    rw [hm, ← h₁]
    rcases h with h | h
    · rw [h]
    · rw [h, size_neg]

/-- A part of the sum. -/
theorem sum_le_size (x : Str odd) (S : Finset (Content odd)) :
    ∑ m ∈ S, ‖(wordBasis odd).repr x m‖ * wordWeight ρ δ m.1 ≤ size ρ δ x := by
  rw [size_eq ρ δ (S := S ∪ ((wordBasis odd).repr x).support) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun m _ _ =>
    mul_nonneg (norm_nonneg _) (wordWeight_nonneg hρ hδ _)

end Size

end HTProof.Strings

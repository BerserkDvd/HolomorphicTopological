module

public import HTProof.Fields.Cotangent
public import HTProof.Uniform.Eta

/-!
# Fields with their momenta as matrices

Layer F, tools for the examples of section 8 of `SPEC.md`. Let `X_i` be fields with values in matrices, with types of
indices for the rows and columns, and let `b_i` be their momenta, with the opposite types. So the entry `(p', p)` of
`b_i` is the momentum of the entry `(p, p')` of `X_i`.

* `cotangentNames`: the entries of all matrices are the fields and momenta of a free theory of the same form, whose
  fields are the entries of the `X_i`. The names of these entries can be chosen (`u`).
* `trace_two`, `trace_three`, `trace_list`: the trace of a product of letters as a trace of matrices whose rows and
  columns have the right types.
* `oneMore`: a set of indices with one more index, for example of a type which occurs only once.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator TensorProduct
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (sizes)
open scoped Classical

/-! ## The names of the entries -/

section Names

variable {κ A I Λ : Type} (q : Types κ A)

/-- **The types of fields and momenta.** The rows of the momentum of `X_i` have the type of the columns of `X_i`, and
the columns of the momentum the type of the rows of `X_i`. -/
def cotangentTypes : Types (κ ⊕ κ) A := ⟨Sum.elim q.src q.tgt, Sum.elim q.tgt q.src⟩

theorem cotangentTypes_opposite (H T : ℕ) (o : κ → Bool) : Opposite (cotangentTypes q) (cotangent H T o) := by
  rintro (i | i) (j | j) h
  · exact absurd rfl h
  · obtain rfl : i = j := by
      by_contra h'
      exact h (ite_eq_right h')
    exact ⟨rfl, rfl⟩
  · obtain rfl : i = j := by
      by_contra h'
      exact h (ite_eq_right h')
    exact ⟨rfl, rfl⟩
  · exact absurd rfl h

variable {q} {τ : I → A} (u : Entry q τ → Λ)

/-- The name of an entry. The entry `(p, p')` of the momentum of `X_i` is the momentum of the entry `(p', p)` of
`X_i`. -/
def cotangentName : Entry (cotangentTypes q) τ → Λ ⊕ Λ
  | ⟨(.inl i, p, p'), h⟩ => .inl (u ⟨(i, p, p'), h⟩)
  | ⟨(.inr i, p, p'), h⟩ => .inr (u ⟨(i, p', p), h.symm⟩)

variable {u} (hu : Function.Injective u) {H T : ℕ} {o : κ → Bool} {o' : Λ → Bool} (ho : ∀ x, o' (u x) = o x.1.1)

/-- **The names of the entries** in the free theory whose fields are the entries of the matrices `X_i`. -/
def cotangentNames : Names (cotangentTypes q) τ (cotangent H T o).odd (cotangent H T o').odd where
  name := cotangentName u
  injective := by
    rintro ⟨⟨i | i, p, p'⟩, h⟩ ⟨⟨j | j, r, r'⟩, h'⟩ hxy
    · have h1 := congrArg Subtype.val (hu (Sum.inl_injective hxy))
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      rfl
    · exact absurd hxy Sum.inl_ne_inr
    · exact absurd hxy Sum.inr_ne_inl
    · have h1 := congrArg Subtype.val (hu (Sum.inr_injective hxy))
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      rfl
  odd_eq := by
    rintro ⟨⟨i | i, p, p'⟩, h⟩
    · exact ho _
    · exact congrArg (· ^^ decide (Odd (H + T - 1))) (ho ⟨(i, p', p), h.symm⟩)

/-- The pairing of the entries is that of the trace of a product of two matrices. -/
theorem cotangentNames_respects : (cotangentNames hu ho : Names (cotangentTypes q) τ (cotangent H T o).odd
    (cotangent H T o').odd).Respects := by
  have h1 (i j : κ) (p p' r r' : I) (h h') : u ⟨(i, p, p'), h⟩ = u ⟨(j, r, r'), h'⟩ ↔ i = j ∧ p = r ∧ p' = r' := by
    refine ⟨fun hxy => ?_, ?_⟩
    · have h2 := congrArg Subtype.val (hu hxy)
      simpa only [Prod.mk.injEq] using h2
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have h3 (a : Λ) (i : κ) (ha : o' a = o i) : exchange (cotangentOdd H T o') (.inl a) (.inr a) =
      exchange (cotangentOdd H T o) (.inl i) (.inr i) := by
    unfold exchange
    refine if_congr ?_ rfl rfl
    simp only [cotangentOdd, Sum.elim_inl, Sum.elim_inr, ha]
  rintro ⟨⟨i | i, p, p'⟩, h⟩ ⟨⟨j | j, r, r'⟩, h'⟩
  · exact (ite_self (0 : ℂ)).symm
  · change (if u ⟨(i, p, p'), h⟩ = u ⟨(j, r', r), h'.symm⟩ then
      (-1 : ℂ) ^ (H + T) * exchange (cotangentOdd H T o') (.inl _) (.inr _) else 0) = if p = r' ∧ p' = r then
        (if i = j then (-1) ^ (H + T) * exchange (cotangentOdd H T o) (.inl i) (.inr i) else 0) else 0
    rw [h3 _ i (ho _), ← ite_and]
    exact if_congr ((h1 _ _ _ _ _ _ _ _).trans and_comm) rfl rfl
  · change (if u ⟨(i, p', p), h.symm⟩ = u ⟨(j, r, r'), h'⟩ then (1 : ℂ) else 0) =
      if p = r' ∧ p' = r then (if i = j then 1 else 0) else 0
    rw [← ite_and]
    exact if_congr ((h1 _ _ _ _ _ _ _ _).trans (by tauto)) rfl rfl
  · exact (ite_self (0 : ℂ)).symm

end Names

/-! ## Matrices with rows and columns of given types -/

section Typed

variable {A I X : Type} [Fintype I] (τ : I → A)

/-- The indices of the type `a`. -/
abbrev Indices (a : A) : Type := {p : I // τ p = a}

/-- There are finitely many indices of each type. This instance does not use a way to compare types. -/
instance indicesFintype (a : A) : Fintype (Indices τ a) :=
  @Subtype.fintype I (fun p => τ p = a) (fun _ => Classical.propDecidable _) _

variable [Ring X] {τ}

/-- The part of a matrix whose rows have the type `a` and whose columns have the type `b`. -/
abbrev typed (a b : A) (M : Matrix I I X) : Matrix (Indices τ a) (Indices τ b) X :=
  M.submatrix Subtype.val Subtype.val

theorem sum_typed {M : Type*} [AddCommMonoid M] {b : A} (F : I → M) (h : ∀ p, τ p ≠ b → F p = 0) :
    ∑ p, F p = ∑ p : Indices τ b, F p :=
  (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun p hp => h p fun h' => hp ⟨⟨p, h'⟩, rfl⟩)
    fun _ => rfl).symm

theorem typed_mul {a b c : A} {M : Matrix I I X} (N : Matrix I I X) (h : ∀ p p', τ p' ≠ b → M p p' = 0) :
    typed (τ := τ) a c (M * N) = typed a b M * typed b c N := by
  ext p r
  change (M * N) p.1 r.1 = ∑ s : Indices τ b, M p.1 s.1 * N s.1 r.1
  rw [Matrix.mul_apply]
  exact sum_typed (fun s => M p.1 s * N s r.1) fun s hs => by rw [h _ s hs, zero_mul]

theorem trace_typed {a : A} {M : Matrix I I X} (h : ∀ p, τ p ≠ a → M p p = 0) :
    M.trace = (typed (τ := τ) a a M).trace := sum_typed (fun p => M p p) h

variable {ι ν : Type} {odd : ι → Bool} {o : ν → Bool} {q : Types ι A} (e : Names q τ odd o) {H : ℕ}

omit [Fintype I] in
theorem block_column (j : Jet ι H) (p p' : I) (h : τ p' ≠ q.tgt j.1) : block e j p p' = 0 :=
  block_zero e fun h' => h h'.2

omit [Fintype I] in
theorem block_row (j : Jet ι H) (p p' : I) (h : τ p ≠ q.src j.1) : block e j p p' = 0 :=
  block_zero e fun h' => h h'.1

/-- The trace of one letter. -/
theorem trace_one (j : Jet ι H) {a : A} (h1 : q.src j.1 = a) :
    (Strings.product (block e) [j]).trace = (typed (τ := τ) a a (block e j)).trace := by
  rw [product_cons, product_nil, mul_one]
  exact trace_typed fun p hp => block_row e j p p (h1 ▸ hp)

/-- The trace of a product of two letters. -/
theorem trace_two (j k : Jet ι H) {a b : A} (h1 : q.src j.1 = a) (h2 : q.tgt j.1 = b) :
    (Strings.product (block e) [j, k]).trace =
      (typed (τ := τ) a b (block e j) * typed b a (block e k)).trace := by
  rw [product_cons, product_cons, product_nil, mul_one, trace_typed (τ := τ) (a := a) fun p hp => ?_,
    typed_mul (b := b) _ fun p p' hp => block_column e j p p' (h2 ▸ hp)]
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun s _ => by rw [block_row e j p s (h1 ▸ hp), zero_mul]

/-- The trace of a product of three letters. -/
theorem trace_three (j k l : Jet ι H) {a b c : A} (h1 : q.src j.1 = a) (h2 : q.tgt j.1 = b) (h3 : q.tgt k.1 = c) :
    (Strings.product (block e) [j, k, l]).trace =
      (typed (τ := τ) a b (block e j) * (typed b c (block e k) * typed c a (block e l))).trace := by
  rw [product_cons, product_cons, product_cons, product_nil, mul_one, trace_typed (τ := τ) (a := a) fun p hp => ?_,
    typed_mul (b := b) _ fun p p' hp => block_column e j p p' (h2 ▸ hp),
    typed_mul (b := c) _ fun p p' hp => block_column e k p p' (h3 ▸ hp)]
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun s _ => by rw [block_row e j p s (h1 ▸ hp), zero_mul]

/-- The trace of a product of letters whose rows and columns have the same type. -/
theorem trace_list {a : A} {w : List (Jet ι H)} (h0 : w ≠ []) (h : ∀ j ∈ w, q.src j.1 = a ∧ q.tgt j.1 = a) :
    (Strings.product (block e) w).trace = (w.map fun j => typed (τ := τ) a a (block e j)).prod.trace := by
  have h1 {w : List (Jet ι H)} (h0 : w ≠ []) (h : ∀ j ∈ w, q.src j.1 = a ∧ q.tgt j.1 = a) :
      typed (τ := τ) a a (Strings.product (block e) w) = (w.map fun j => typed (τ := τ) a a (block e j)).prod := by
    induction w with
    | nil => exact absurd rfl h0
    | cons j w ih =>
      have hj := h j List.mem_cons_self
      rcases w with _ | ⟨j', w⟩
      · rw [product_cons, product_nil, mul_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      · rw [product_cons, typed_mul (b := a) _ fun p p' hp => block_column e j p p' (hj.2 ▸ hp), List.map_cons,
          List.prod_cons, ih (List.cons_ne_nil _ _) fun i hi => h i (List.mem_cons_of_mem _ hi)]
  rw [← h1 h0 h]
  refine trace_typed fun p hp => ?_
  obtain ⟨j, w, rfl⟩ := List.exists_cons_of_ne_nil h0
  rw [product_cons, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun s _ => by
    rw [block_row e j p s ((h j List.mem_cons_self).1 ▸ hp), zero_mul]

end Typed

/-! ## Finite sets of indices with one index of a type -/

section OneMore

variable {A J : Type} (f : A) (τ : J → A)

/-- The indices `J` with the types `τ`, and one more index of the type `f`. -/
def oneMore : Option J → A := fun p => p.elim f τ

variable {f τ}

theorem sizes_oneMore [Finite J] (h : ∀ p, τ p ≠ f) : sizes (oneMore f τ) f = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨⟨none, rfl⟩⟩⟩
  rintro ⟨_ | p, hp⟩ ⟨_ | p', hp'⟩
  · rfl
  · exact absurd hp' (h p')
  · exact absurd hp (h p)
  · exact absurd hp (h p)

theorem card_oneMore [Fintype J] {a : A} (h : a ≠ f) :
    Fintype.card (Indices (oneMore f fun _ : J => a) a) = Fintype.card J := by
  refine (Fintype.card_congr (Equiv.ofBijective (fun p : J => (⟨some p, rfl⟩ : Indices (oneMore f fun _ : J => a) a))
    ⟨fun p p' h => Option.some_injective _ (congrArg Subtype.val h), ?_⟩)).symm
  rintro ⟨_ | p, hp⟩
  · exact absurd hp.symm h
  · exact ⟨p, rfl⟩

end OneMore

end HTProof.Uniform
end

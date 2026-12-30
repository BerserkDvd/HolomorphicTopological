module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The number of index loops

Layer A. Consider a finite set `X` which is divided into pairs, and a permutation `τ` of `X`. The cycles of `τ` are
words, and the pairs join the letters of the words. The matrix indices of a product of traces of these words, whose
letters are contracted in pairs, are constant along the index loops, which are the classes of `τ x ∼ μ x`, where `μ x`
is the partner of `x`. This is the relation of Euler for a surface with several components
(`card_loops_add_card_words_le`):
```
index loops + words ≤ pairs + 2 components.
```
The proof counts dimensions. A function which is constant along the index loops has differences along the words, and a
function which is constant on the words has differences along the pairs. These differences are orthogonal to each other.
-/

@[expose] public section
noncomputable section

namespace HTProof.IndexLoops

open Function Module
open scoped Classical

variable {X V B Y : Type*} (γ : V × Fin 2 ≃ X) (τ : Equiv.Perm X)

/-- The other element of a pair. -/
def partner : Equiv.Perm X := (γ.symm.trans ((Equiv.refl V).prodCongr (Equiv.swap 0 1))).trans γ

theorem partner_apply (v : V) (k : Fin 2) : partner γ (γ (v, k)) = γ (v, Equiv.swap 0 1 k) := by simp [partner]

theorem partner_partner (x : X) : partner γ (partner γ x) = x := by
  obtain ⟨⟨v, k⟩, rfl⟩ := γ.surjective x
  rw [partner_apply, partner_apply, Equiv.swap_apply_self]

/-- Two elements belong to the same index loop. -/
def LoopRel (x y : X) : Prop := ∃ s, x = τ s ∧ y = partner γ s

/-- Two elements belong to the same word. -/
def WordRel (x y : X) : Prop := y = τ x

/-- Two elements belong to the same component. -/
def ComponentRel (x y : X) : Prop := y = τ x ∨ y = partner γ x

/-! ## Functions which are constant on classes -/

section Constant
variable (r : X → X → Prop)

/-- The functions which are constant on the classes of a relation. -/
def liftEquiv : {f : X → Y // ∀ x y, r x y → f x = f y} ≃ (Quot r → Y) where
  toFun f := Quot.lift f.1 f.2
  invFun g := ⟨fun x => g (Quot.mk r x), fun _ _ h => congrArg g (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quot.inductionOn q fun _ => rfl

theorem card_constant [Finite X] :
    Nat.card {f : X → Y // ∀ x y, r x y → f x = f y} = Nat.card Y ^ Nat.card (Quot r) := by
  rw [Nat.card_congr (liftEquiv r), Nat.card_fun]

/-- The real functions which are constant on the classes of a relation. -/
def constant : Submodule ℝ (X → ℝ) where
  carrier := {f | ∀ x y, r x y → f x = f y}
  add_mem' hf hg x y h := congrArg₂ (· + ·) (hf x y h) (hg x y h)
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hf x y h := congrArg (c * ·) (hf x y h)

theorem finrank_constant [Finite X] : finrank ℝ (constant r) = Nat.card (Quot r) := by
  have := Fintype.ofFinite (Quot r)
  let e : constant r ≃ₗ[ℝ] (Quot r → ℝ) :=
    { liftEquiv r with
      map_add' := fun f g => funext fun q => Quot.inductionOn q fun _ => rfl
      map_smul' := fun c f => funext fun q => Quot.inductionOn q fun _ => rfl }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Constant

/-! ## Euler's relation -/

section Euler
variable [Fintype X]

/-- The difference of a function along a permutation. -/
def difference (π : Equiv.Perm X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) := LinearMap.funLeft ℝ ℝ π - LinearMap.id

omit [Fintype X] in
theorem difference_apply (π : Equiv.Perm X) (f : X → ℝ) (x : X) : difference π f x = f (π x) - f x := rfl

/-- The dimension of a space of functions, from the differences and the functions without differences. -/
theorem finrank_le_map_add (π : Equiv.Perm X) (F C : Submodule ℝ (X → ℝ)) (h : ∀ f ∈ F, difference π f = 0 → f ∈ C) :
    finrank ℝ F ≤ finrank ℝ (F.map (difference π)) + finrank ℝ C := by
  let D := (difference π).domRestrict F
  have h1 := LinearMap.finrank_range_add_finrank_ker D
  have h2 : LinearMap.range D = F.map (difference π) := LinearMap.range_domRestrict _ _
  have h3 : finrank ℝ (LinearMap.ker D) ≤ finrank ℝ C := by
    let j : LinearMap.ker D →ₗ[ℝ] C := LinearMap.codRestrict C (F.subtype ∘ₗ (LinearMap.ker D).subtype)
      fun f => h _ f.1.2 (LinearMap.mem_ker.mp f.2)
    exact LinearMap.finrank_le_finrank_of_injective (f := j) fun f g hfg =>
      Subtype.ext (Subtype.ext (congrArg (fun h : C => h.1) hfg))
  rw [← h1, h2]
  omega

variable [Fintype V]

/-- **Euler's relation.** The number of the index loops and the number of the words are together at most the number of
the pairs and twice the number of the components. -/
theorem card_loops_add_card_words_le : Nat.card (Quot (LoopRel γ τ)) + Nat.card (Quot (WordRel τ)) ≤
    Fintype.card V + 2 * Nat.card (Quot (ComponentRel γ τ)) := by
  let μ := partner γ
  let F := constant (LoopRel γ τ)
  let W := constant (WordRel τ)
  let C := constant (ComponentRel γ τ)
  have hF {f : X → ℝ} (hf : f ∈ F) (x : X) : f (τ x) = f (μ x) := hf _ _ ⟨x, rfl, rfl⟩
  have hW {f : X → ℝ} (hf : f ∈ W) (x : X) : f x = f (τ x) := hf _ _ rfl
  -- the functions which are constant on the components
  have h1 : finrank ℝ F ≤ finrank ℝ (F.map (difference τ)) + finrank ℝ C := by
    refine finrank_le_map_add τ F C fun f hf h x y hxy => ?_
    have h2 (x : X) : f (τ x) = f x := sub_eq_zero.mp (congrFun h x)
    rcases hxy with rfl | rfl
    · exact (h2 x).symm
    · exact (h2 x).symm.trans (hF hf x)
  have h2 : finrank ℝ W ≤ finrank ℝ (W.map (difference μ)) + finrank ℝ C := by
    refine finrank_le_map_add μ W C fun f hf h x y hxy => ?_
    rcases hxy with rfl | rfl
    · exact hW hf x
    · exact (sub_eq_zero.mp (congrFun h x)).symm
  -- all differences change their sign for the partner
  let A : Submodule ℝ (X → ℝ) :=
    { carrier := {b | ∀ x, b (μ x) = -b x}
      add_mem' := fun ha hb x => by rw [Pi.add_apply, Pi.add_apply, ha x, hb x]; ring
      zero_mem' := fun x => by simp
      smul_mem' := fun c b hb x => by rw [Pi.smul_apply, Pi.smul_apply, hb x, smul_neg] }
  have h3 : F.map (difference τ) ≤ A := by
    rintro _ ⟨f, hf, rfl⟩ x
    have h4 := hF hf (μ x)
    rw [show μ (μ x) = x from partner_partner γ x] at h4
    rw [difference_apply, difference_apply, h4, hF hf x]
    ring
  have h4 : W.map (difference μ) ≤ A := by
    rintro _ ⟨f, -, rfl⟩ x
    rw [difference_apply, difference_apply, show μ (μ x) = x from partner_partner γ x]
    ring
  have h5 : F.map (difference τ) ⊓ W.map (difference μ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun b hb => ?_
    obtain ⟨⟨f, hf, hf'⟩, ⟨w, hw, hw'⟩⟩ := hb
    have h6 : ∑ x, b x * w x = 0 := by
      have h7 : ∑ x, f (τ x) * w (τ x) = ∑ x, f x * w x := Equiv.sum_comp τ fun x => f x * w x
      calc ∑ x, b x * w x = ∑ x, (f (τ x) * w (τ x) - f x * w x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← hf', difference_apply, hW hw x]
            ring
        _ = 0 := by rw [Finset.sum_sub_distrib, h7, sub_self]
    have h7 : ∑ x, b x * w (μ x) = 0 := by
      have h8 : ∑ x, b (μ x) * w (μ x) = ∑ x, b x * w x := Equiv.sum_comp μ fun x => b x * w x
      have h9 : ∑ x, b (μ x) * w (μ x) = -∑ x, b x * w (μ x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [h3 ⟨f, hf, hf'⟩ x, neg_mul]
      linarith
    have h8 : ∑ x, b x * b x = 0 := by
      calc ∑ x, b x * b x = ∑ x, (b x * w (μ x) - b x * w x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            conv_lhs => rw [← hw']
            rw [← hw', difference_apply]
            ring
        _ = 0 := by rw [Finset.sum_sub_distrib, h6, h7, sub_zero]
    funext x
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (b x)).mp h8 x
      (Finset.mem_univ x))
  have h6 : finrank ℝ A ≤ Fintype.card V := by
    let j : A →ₗ[ℝ] (V → ℝ) := (LinearMap.funLeft ℝ ℝ fun v => γ (v, 0)) ∘ₗ A.subtype
    have h7 : Injective j := by
      refine (injective_iff_map_eq_zero j).mpr fun b hb => Subtype.ext (funext fun x => ?_)
      obtain ⟨⟨v, k⟩, rfl⟩ := γ.surjective x
      have h8 : b.1 (γ (v, 0)) = 0 := congrFun hb v
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · exact h8
      · have h9 := b.2 (γ (v, 0))
        rw [show μ (γ (v, 0)) = γ (v, 1) from partner_apply γ v 0, h8, neg_zero] at h9
        exact h9
    have h8 := LinearMap.finrank_le_finrank_of_injective h7
    rwa [finrank_fintype_fun_eq_card] at h8
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (F.map (difference τ)) (W.map (difference μ))
  rw [h5, finrank_bot, add_zero] at h7
  have h8 := Submodule.finrank_mono (sup_le h3 h4)
  have h9 := finrank_constant (LoopRel γ τ)
  have h10 := finrank_constant (WordRel τ)
  have h11 := finrank_constant (ComponentRel γ τ)
  change finrank ℝ F = _ at h9
  change finrank ℝ W = _ at h10
  change finrank ℝ C = _ at h11
  omega

omit [Fintype X] [Fintype V] in
/-- **Words of two kinds.** For every `b : B` there is a word with the kind `b`, and every component contains a word
without a kind. So the words are at least as many as the components and the kinds. -/
theorem exists_word_map {B : Type*} (kind : X → Option B) (hτ : ∀ x, kind (τ x) = kind x)
    (hB : ∀ b, ∃ x, kind x = some b)
    (hc : ∀ x, ∃ y, kind y = none ∧ Quot.mk (ComponentRel γ τ) y = Quot.mk (ComponentRel γ τ) x) :
    ∃ Ψ : Quot (WordRel τ) → Quot (ComponentRel γ τ) ⊕ B, Surjective Ψ ∧
      ∀ x, kind x = none → Ψ (Quot.mk _ x) = .inl (Quot.mk _ x) := by
  let Φ : Quot (WordRel τ) → Option B × Quot (ComponentRel γ τ) := fun w =>
    (Quot.lift kind (fun x y h => by rw [show y = τ x from h, hτ]) w,
      Quot.lift (Quot.mk (ComponentRel γ τ)) (fun x y h => Quot.sound (Or.inl h)) w)
  let Ψ : Quot (WordRel τ) → Quot (ComponentRel γ τ) ⊕ B := fun w => (Φ w).1.elim (.inl (Φ w).2) .inr
  have h0 (x : X) : Ψ (Quot.mk _ x) = (kind x).elim (.inl (Quot.mk (ComponentRel γ τ) x)) .inr := rfl
  refine ⟨Ψ, ?_, fun x hx => by rw [h0, hx, Option.elim_none]⟩
  rintro (c | b)
  · obtain ⟨x, rfl⟩ := Quot.exists_rep c
    obtain ⟨y, h2, h3⟩ := hc x
    exact ⟨Quot.mk _ y, by rw [h0, h2, Option.elim_none, h3]⟩
  · obtain ⟨x, hx⟩ := hB b
    exact ⟨Quot.mk _ x, by rw [h0, hx, Option.elim_some]⟩

/-- **The number of the index loops** is at most the number of the pairs minus the number of the kinds plus the number
of the components. -/
theorem card_loops_add_card_le [Fintype B] (kind : X → Option B) (hτ : ∀ x, kind (τ x) = kind x)
    (hB : ∀ b, ∃ x, kind x = some b)
    (hc : ∀ x, ∃ y, kind y = none ∧ Quot.mk (ComponentRel γ τ) y = Quot.mk (ComponentRel γ τ) x) :
    Nat.card (Quot (LoopRel γ τ)) + Fintype.card B ≤
      Fintype.card V + Nat.card (Quot (ComponentRel γ τ)) := by
  obtain ⟨Ψ, h1, -⟩ := exists_word_map γ τ kind hτ hB hc
  have h2 := Nat.card_le_card_of_surjective Ψ h1
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := B)] at h2
  have h3 := card_loops_add_card_words_le γ τ
  omega

/-- **The largest number of index loops** for one component. Then there is only one word without a kind. -/
theorem same_word_of_card_loops [Fintype B] (kind : X → Option B) (hτ : ∀ x, kind (τ x) = kind x)
    (hB : ∀ b, ∃ x, kind x = some b)
    (hc : ∀ x, ∃ y, kind y = none ∧ Quot.mk (ComponentRel γ τ) y = Quot.mk (ComponentRel γ τ) x)
    (h₁ : Nat.card (Quot (ComponentRel γ τ)) = 1)
    (h₂ : Fintype.card V + 1 ≤ Nat.card (Quot (LoopRel γ τ)) + Fintype.card B) {x y : X} (hx : kind x = none)
    (hy : kind y = none) : Quot.mk (WordRel τ) x = Quot.mk (WordRel τ) y := by
  obtain ⟨Ψ, h1, h2⟩ := exists_word_map γ τ kind hτ hB hc
  have h3 := card_loops_add_card_words_le γ τ
  have h4 : Bijective Ψ := h1.bijective_of_nat_card_le (by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := B)]
    omega)
  have h5 : Subsingleton (Quot (ComponentRel γ τ)) := (Nat.card_eq_one_iff_unique.mp h₁).1
  exact h4.1 ((h2 x hx).trans ((congrArg _ (h5.elim _ _)).trans (h2 y hy).symm))

end Euler

/-! ## The sum over the indices -/

section Indices
variable [Fintype X] [Fintype V] {R c n K : Type*} [CommRing R] [Fintype c] [Fintype n]

/-- **The sum over all indices.** The matrix indices `c` are pairs of an index in `n` and a kind in `K`. The letters of
the words are matrices which preserve the kind, and a letter `x` with a mark has only the kinds in `S x`. Then the sum
over the indices, with the contractions of the pairs, is `|n| ^ loops` times the number of the ways to choose a kind for
every component. -/
theorem sum_indices (e : c ≃ n × K) (S : X → Finset K) (mark : X → Prop) :
    ∑ a : X → c, (∏ x, if mark x → (e (a x)).2 ∈ S x then (1 : R) else 0) *
      ∏ v, (if a (γ (v, 0)) = a (τ (γ (v, 1))) ∧ a (τ (γ (v, 0))) = a (γ (v, 1)) ∧
        (e (a (γ (v, 0)))).2 = (e (a (τ (γ (v, 0))))).2 then (1 : R) else 0) =
          (Nat.card {h : Quot (ComponentRel γ τ) → K // ∀ x, mark x → h (Quot.mk _ x) ∈ S x} : R) *
            (Fintype.card n : R) ^ Nat.card (Quot (LoopRel γ τ)) := by
  let Good (a : X → c) : Prop := (∀ x, mark x → (e (a x)).2 ∈ S x) ∧ ∀ v, a (γ (v, 0)) = a (τ (γ (v, 1))) ∧
    a (τ (γ (v, 0))) = a (γ (v, 1)) ∧ (e (a (γ (v, 0)))).2 = (e (a (τ (γ (v, 0))))).2
  have h1 (a : X → c) : (∏ x, if mark x → (e (a x)).2 ∈ S x then (1 : R) else 0) *
      ∏ v, (if a (γ (v, 0)) = a (τ (γ (v, 1))) ∧ a (τ (γ (v, 0))) = a (γ (v, 1)) ∧
        (e (a (γ (v, 0)))).2 = (e (a (τ (γ (v, 0))))).2 then (1 : R) else 0) = if Good a then 1 else 0 := by
    rw [Finset.prod_ite_zero, Finset.prod_ite_zero, Finset.prod_const_one, Finset.prod_const_one]
    simp only [Finset.mem_univ, true_implies, Good, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_boole]
  -- the kinds are constant on the components, and the other indices are constant on the loops
  have h2 {a : X → c} (ha : Good a) (x : X) : a (τ x) = a (partner γ x) := by
    obtain ⟨⟨v, k⟩, rfl⟩ := γ.surjective x
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [partner_apply, Equiv.swap_apply_left]
      exact (ha.2 v).2.1
    · rw [partner_apply, Equiv.swap_apply_right]
      exact (ha.2 v).1.symm
  have h3 {a : X → c} (ha : Good a) (x : X) : (e (a x)).2 = (e (a (τ x))).2 := by
    obtain ⟨⟨v, k⟩, rfl⟩ := γ.surjective x
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact (ha.2 v).2.2
    · rw [← (ha.2 v).1, ← (ha.2 v).2.1]
      exact (ha.2 v).2.2.symm
  have h4 {a : X → c} (ha : Good a) (x y : X) (h : ComponentRel γ τ x y) : (e (a x)).2 = (e (a y)).2 := by
    rcases h with rfl | rfl
    · exact h3 ha x
    · rw [← h2 ha]
      exact h3 ha x
  let E : {a : X → c // Good a} ≃ {h : Quot (ComponentRel γ τ) → K // ∀ x, mark x → h (Quot.mk _ x) ∈ S x} ×
      {f : X → n // ∀ x y, LoopRel γ τ x y → f x = f y} :=
    { toFun := fun a => (⟨Quot.lift (fun x => (e (a.1 x)).2) (h4 a.2), a.2.1⟩,
        ⟨fun x => (e (a.1 x)).1, fun x y ⟨s, hx, hy⟩ => by
          rw [hx, hy]
          exact congrArg (fun b => (e b).1) (h2 a.2 s)⟩)
      invFun := fun p => ⟨fun x => e.symm (p.2.1 x, p.1.1 (Quot.mk _ x)), by
        have h6 (x : X) : (Quot.mk (ComponentRel γ τ) (τ x)) = Quot.mk _ x := by
          refine (Quot.sound ?_).symm
          exact Or.inl rfl
        have h7 (x : X) : (Quot.mk (ComponentRel γ τ) (partner γ x)) = Quot.mk _ x := by
          refine (Quot.sound ?_).symm
          exact Or.inr rfl
        have h8 (x : X) : p.2.1 (τ x) = p.2.1 (partner γ x) := p.2.2 _ _ ⟨x, rfl, rfl⟩
        have h9 (v : V) : partner γ (γ (v, 0)) = γ (v, 1) := partner_apply γ v 0
        have h10 (v : V) : partner γ (γ (v, 1)) = γ (v, 0) := partner_apply γ v 1
        refine ⟨fun x hx => ?_, fun v => ⟨?_, ?_, ?_⟩⟩ <;> beta_reduce
        · rw [Equiv.apply_symm_apply]
          exact p.1.2 x hx
        · rw [h8, h6, h10, ← h10 v, h7]
        · rw [h8, h6, h9, ← h9 v, h7]
        · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h6]⟩
      left_inv := fun a => Subtype.ext (funext fun x => e.symm_apply_apply _)
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext (funext fun q => ?_)) (Subtype.ext (funext fun x => ?_))
        · obtain ⟨x, rfl⟩ := Quot.exists_rep q
          exact congrArg Prod.snd (e.apply_symm_apply _)
        · exact congrArg Prod.fst (e.apply_symm_apply _) }
  have h6 := Nat.card_congr E
  rw [Nat.card_prod, card_constant, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card (α := n)] at h6
  rw [h6, Nat.cast_mul, Nat.cast_pow]

omit [Fintype V] in
/-- If every component contains a letter with a mark, and all these letters have the same kinds `S`, there are
`|S| ^ components` choices of the kinds. -/
theorem card_kinds (S : Finset K) (mark : X → Prop)
    (hc : ∀ x, ∃ y, mark y ∧ Quot.mk (ComponentRel γ τ) y = Quot.mk (ComponentRel γ τ) x) :
    Nat.card {h : Quot (ComponentRel γ τ) → K // ∀ x, mark x → h (Quot.mk _ x) ∈ S} =
      S.card ^ Nat.card (Quot (ComponentRel γ τ)) := by
  let E : {h : Quot (ComponentRel γ τ) → K // ∀ x, mark x → h (Quot.mk _ x) ∈ S} ≃ (Quot (ComponentRel γ τ) → S) :=
    { toFun := fun h q => ⟨h.1 q, by
        obtain ⟨x, rfl⟩ := Quot.exists_rep q
        obtain ⟨y, hy, hxy⟩ := hc x
        rw [← hxy]
        exact h.2 y hy⟩
      invFun := fun h => ⟨fun q => (h q).1, fun x _ => (h _).2⟩
      left_inv := fun h => rfl
      right_inv := fun h => rfl }
  rw [Nat.card_congr E, Nat.card_fun, Nat.card_eq_fintype_card (α := S), Fintype.card_coe]

end Indices

end HTProof.IndexLoops
end
end

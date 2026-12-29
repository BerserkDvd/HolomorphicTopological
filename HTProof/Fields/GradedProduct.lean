module

public import HTProof.Fields.OrderedJets

/-!
# Reordering homogeneous jets

Layer F, statement F2. Pairwise graded commutation implies the sign
rule for reordering an arbitrary differentiated word. All derivatives
are even. The list argument takes place in an associative algebra.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial

variable {k k' H : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

noncomputable def koszulPairs (b : Fin k → Fin k → ℂ) : List (Fin k) → ℂ
  | [] => 1
  | i :: t => (t.map (b i)).prod * koszulPairs b t

theorem perm_pairs (f : Fin k → A) (b : Fin k → Fin k → ℂ)
    (hb : ∀ i j, b i j • (f i * f j) = b j i • (f j * f i))
    {t u : List (Fin k)} (h : t.Perm u) :
    koszulPairs b t • (t.map f).prod = koszulPairs b u • (u.map f).prod := by
  induction h with
  | nil => rfl
  | trans _ _ ht hu => exact ht.trans hu
  | cons i h ih =>
    simp only [koszulPairs, List.map_cons, List.prod_cons, (h.map (b i)).prod_eq,
      mul_smul, ← mul_smul_comm, ih]
  | swap i j t =>
    simp only [koszulPairs, List.map_cons, List.prod_cons, ← mul_assoc]
    have he (x y z w : ℂ) : x * y * z * w = (y * z * w) * x := by ring
    rw [he (b j i), he (b i j), mul_comm (t.map (b i)).prod (t.map (b j)).prod,
      mul_smul _ (b j i), mul_smul _ (b i j), ← smul_mul_assoc (b j i), ← smul_mul_assoc (b i j), hb j i]

theorem pairs_ofFn (b : Fin k → Fin k → ℂ) (u : Fin k' → Fin k) :
    koszulPairs b (List.ofFn u) =
      ∏ i, ∏ j, if i < j then b (u i) (u j) else 1 := by
  induction k' with
  | zero => simp [koszulPairs]
  | succ k' ih =>
    rw [List.ofFn_succ, koszulPairs, List.map_ofFn, List.prod_ofFn, ih, Fin.prod_univ_succ]
    simp [Fin.prod_univ_succ]

omit [Algebra ℂ A] in
/-- The ordered product as the product of a list. -/
theorem orderedProduct_ofFn (f : Fin k → A) : orderedProduct f = (List.ofFn f).prod := by
  induction k with
  | zero => simp [orderedProduct]
  | succ k ih => rw [orderedProduct, ih, List.ofFn_succ, List.prod_cons]

def Super (s : Finset (Fin k)) (L : Letters d k) : Prop :=
  ∀ i j p q, L.jet i p * L.jet j q =
    (if i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1) • (L.jet j q * L.jet i p)

noncomputable def letterSign (s : Finset (Fin k)) (τ : Fin k ≃ Fin k') :=
  ∏ i, ∏ j, if i < j then
    (if τ j < τ i ∧ i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1) else 1

theorem letterSign_sq (s : Finset (Fin k)) (τ : Fin k ≃ Fin k') :
    letterSign s τ * letterSign s τ = 1 := by
  rw [letterSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp

theorem ordered_move (s : Finset (Fin k)) (τ : Fin k ≃ Fin k') (f : Fin k → A)
    (hf : ∀ i j, f i * f j = (if i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1) • (f j * f i)) :
    orderedProduct (f ∘ τ.symm) = letterSign s τ • orderedProduct f := by
  have hk : k = k' := by simpa using Fintype.card_congr τ
  subst k'
  let b := fun i j => if τ j < τ i ∧ i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1
  have hb (i j) : b i j • (f i * f j) = b j i • (f j * f i) := by
    rcases lt_trichotomy (τ i) (τ j) with h|h|h
    · simpa [b,h,h.not_gt,and_comm] using hf i j
    · rw [τ.injective h]
    · simpa [b,h,h.not_gt,and_comm] using (hf j i).symm
  have hp : (List.ofFn τ.symm).Perm (List.ofFn (id : Fin k → Fin k)) :=
    Equiv.Perm.ofFn_comp_perm τ.symm id
  have he : koszulPairs b (List.ofFn τ.symm) = 1 := by
    rw [pairs_ofFn]
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
    by_cases h : i < j
    · simp [b,h,h.not_gt]
    · simp [h]
  have h := perm_pairs f b hb hp
  rw [he, one_smul, pairs_ofFn, List.map_ofFn, List.map_ofFn] at h
  rw [orderedProduct_ofFn, orderedProduct_ofFn]
  exact h

theorem Letters.realize_move {s : Finset (Fin k)} {L : Letters d k} {L' : Letters d k'}
    (h : Super s L) (τ : Fin k ≃ Fin k') (hL : ∀ i, L'.jet (τ i) = L.jet i)
    (P : Jets (Fin k) H) :
    L'.realize (rename (Prod.map τ id) P) = letterSign s τ • L.realize P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add, map_add, h, h', map_add, smul_add]
  | monomial p c =>
    rw [rename_monomial, Letters.realize_monomial, Letters.realize_monomial, smul_comm]
    congr 1
    unfold Letters.word
    rw [← ordered_move s τ _ (fun i j => h i j _ _)]
    apply congrArg orderedProduct
    funext i
    obtain ⟨j,rfl⟩ := τ.surjective i
    have hi : Function.Injective (Prod.map τ (id : Fin H → Fin H)) :=
      τ.injective.prodMap Function.injective_id
    rw [Function.comp_apply, Equiv.symm_apply_apply, hL]
    exact congrArg (L.jet j) (funext fun a =>
      Finsupp.mapDomain_apply_of_injective hi p (j,a))

end HTProof.Pairing

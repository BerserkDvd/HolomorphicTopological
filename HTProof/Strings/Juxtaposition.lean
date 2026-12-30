module

public import HTProof.Strings.LetterMaps

/-!
# Words side by side

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. Products of cyclic words are given by letters
`i 1, …, i k` and a permutation `π`, which maps every letter to the next one of its word (`cycleProduct`). If two such
lists of letters are written one after the other, the permutation is `sideBySide σ π`, and by `cycleProduct_sideBySide`
the product of words is the product of the two.

* `cycleProduct_rotate`: for the cyclic permutation of all letters the product is one word.
* `exists_cycle`: by another numbering of the letters every permutation becomes a cyclic permutation next to a
  permutation of the remaining letters. So a statement about all products of words follows from the statements for one
  word and for two products side by side.
* `letterSign_renumberSecond`, `letterSign_flip`, `letterSign_rotate`: the signs of Koszul if the letters of the second
  list are written in another order, if the two lists are exchanged, and if the first letter is moved to the end.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Pairing (letterSign)
open Point (par)
open scoped Classical

/-! ## Two lists of places one after the other -/

section Order

variable {m k N : ℕ}

theorem castAdd_lt_natAdd (i : Fin m) (j : Fin k) : Fin.castAdd k i < Fin.natAdd m j :=
  Fin.lt_def.mpr (by rw [Fin.val_castAdd, Fin.val_natAdd]; omega)

theorem natAdd_lt_natAdd {i j : Fin k} : Fin.natAdd m i < Fin.natAdd m j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left]

theorem castAdd_lt_castAdd {i j : Fin m} : Fin.castAdd k i < Fin.castAdd k j ↔ i < j := Iff.rfl

/-- Two increasing lists one after the other, if the second one is after the first one. -/
theorem append_strictMono {f : Fin m → Fin N} {g : Fin k → Fin N} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i j, f i < g j) : StrictMono (Fin.append f g) := fun x y hxy => by
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y => rw [Fin.append_left, Fin.append_left]; exact hf (castAdd_lt_castAdd.mp hxy)
    | right y => rw [Fin.append_left, Fin.append_right]; exact h x y
  | right x =>
    induction y using Fin.addCases with
    | left y => exact absurd hxy (castAdd_lt_natAdd y x).not_gt
    | right y => rw [Fin.append_right, Fin.append_right]; exact hg (natAdd_lt_natAdd.mp hxy)

theorem append_surjective {Y : Type*} {f : Fin m → Y} {g : Fin k → Y} (h : ∀ s, (∃ i, f i = s) ∨ ∃ j, g j = s) :
    Function.Surjective (Fin.append f g) := fun s => by
  rcases h s with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨Fin.castAdd k x, Fin.append_left _ _ _⟩
  · exact ⟨Fin.natAdd m x, Fin.append_right _ _ _⟩

end Order

/-! ## Two permutations side by side -/

section SideBySide

variable {m k : ℕ}

/-- **Two permutations side by side.** -/
def sideBySide (σ : Perm (Fin m)) (π : Perm (Fin k)) : Perm (Fin (m + k)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ π)

variable (σ : Perm (Fin m)) (π : Perm (Fin k))

@[simp] theorem sideBySide_left (s : Fin m) : sideBySide σ π (Fin.castAdd k s) = Fin.castAdd k (σ s) := by
  simp [sideBySide, Equiv.permCongr_apply]

@[simp] theorem sideBySide_right (s : Fin k) : sideBySide σ π (Fin.natAdd m s) = Fin.natAdd m (π s) := by
  simp [sideBySide, Equiv.permCongr_apply]

/-- A permutation which respects the two parts consists of its restrictions side by side. -/
theorem eq_sideBySide {τ : Perm (Fin (m + k))} (h1 : ∀ s, τ (Fin.castAdd k s) = Fin.castAdd k (σ s))
    (h2 : ∀ s, τ (Fin.natAdd m s) = Fin.natAdd m (π s)) : τ = sideBySide σ π := by
  refine Equiv.ext fun s => ?_
  induction s using Fin.addCases with
  | left s => rw [h1, sideBySide_left]
  | right s => rw [h2, sideBySide_right]

/-- Another numbering of the second list of letters. -/
def renumberSecond (m : ℕ) {k k' : ℕ} (ρ : Fin k ≃ Fin k') : Fin (m + k) ≃ Fin (m + k') :=
  finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr ρ).trans finSumFinEquiv)

section Renumber

variable {k' : ℕ} (ρ : Fin k ≃ Fin k')

@[simp] theorem renumberSecond_left (s : Fin m) : renumberSecond m ρ (Fin.castAdd k s) = Fin.castAdd k' s := by
  simp [renumberSecond]

@[simp] theorem renumberSecond_right (s : Fin k) : renumberSecond m ρ (Fin.natAdd m s) = Fin.natAdd m (ρ s) := by
  simp [renumberSecond]

theorem renumberSecond_sideBySide :
    (renumberSecond m ρ).permCongr (sideBySide σ π) = sideBySide σ (ρ.permCongr π) := by
  refine Equiv.ext fun s => ?_
  obtain ⟨s, rfl⟩ := (renumberSecond m ρ).surjective s
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  induction s using Fin.addCases with
  | left s => simp
  | right s => simp

theorem append_renumberSecond {Y : Type*} (a : Fin m → Y) (i : Fin k → Y) :
    Fin.append a i ∘ (renumberSecond m ρ).symm = Fin.append a (i ∘ ρ.symm) := by
  funext s
  obtain ⟨s, rfl⟩ := (renumberSecond m ρ).surjective s
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  induction s using Fin.addCases with
  | left s => simp
  | right s => simp

end Renumber

theorem flip_sideBySide : (finAddFlip : Fin (m + k) ≃ Fin (k + m)).permCongr (sideBySide σ π) = sideBySide π σ := by
  refine Equiv.ext fun s => ?_
  obtain ⟨s, rfl⟩ := (finAddFlip : Fin (m + k) ≃ Fin (k + m)).surjective s
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  induction s using Fin.addCases with
  | left s => simp only [sideBySide_left, finAddFlip_apply_castAdd, sideBySide_right]
  | right s => simp only [sideBySide_right, finAddFlip_apply_natAdd, sideBySide_left]

theorem append_flip {Y : Type*} (i : Fin m → Y) (j : Fin k → Y) :
    Fin.append i j ∘ (finAddFlip : Fin (m + k) ≃ Fin (k + m)).symm = Fin.append j i := by
  funext s
  obtain ⟨s, rfl⟩ := (finAddFlip : Fin (m + k) ≃ Fin (k + m)).surjective s
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  induction s using Fin.addCases with
  | left s => rw [finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  | right s => rw [finAddFlip_apply_natAdd, Fin.append_right, Fin.append_left]

/-- The case in which all letters are different. -/
private theorem sideBySide_different (o : Fin (m + k) → Bool) : cycleProduct o (sideBySide σ π) (fun s => [s]) =
    cycleProduct o σ (fun s => [Fin.castAdd k s]) * cycleProduct o π fun s => [Fin.natAdd m s] := by
  refine eq_of_value (ħ := 1) one_ne_zero fun n => ?_
  rw [map_mul, value_cycleProduct, value_cycleProduct, value_cycleProduct, one_pow, one_pow, one_pow, one_smul,
    one_smul, one_smul, cycleValue, cycleValue, cycleValue, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Fin.appendEquiv m k).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← List.prod_append, ← List.ofFn_fin_append]
  refine congrArg (fun f : Fin (m + k) → Entries o (Fin n) => (List.ofFn f).prod) (funext fun s => ?_)
  induction s using Fin.addCases with
  | left s => simp [Fin.appendEquiv]
  | right s => simp [Fin.appendEquiv]

variable {I : Type} (odd : I → Bool)

/-- **The product of words for two lists of letters side by side.** -/
theorem cycleProduct_sideBySide (i : Fin m → I) (j : Fin k → I) :
    cycleProduct odd (sideBySide σ π) (fun s => [Fin.append i j s]) =
      cycleProduct odd σ (fun s => [i s]) * cycleProduct odd π fun s => [j s] := by
  have h := congrArg (mapWords (odd := odd ∘ Fin.append i j) (odd' := odd) (Fin.append i j) fun _ => rfl)
    (sideBySide_different σ π (odd ∘ Fin.append i j))
  rw [map_mul, mapWords_cycleProduct, mapWords_cycleProduct, mapWords_cycleProduct] at h
  simpa using h

end SideBySide

/-! ## One word, and the parity -/

section Rotate

variable {I : Type} (odd : I → Bool)

theorem deg_flatten {n : ℕ} (w : Fin n → List I) : deg odd (List.ofFn w).flatten = ∑ x, deg odd (w x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.flatten_cons, deg_append, ih, Fin.sum_univ_succ]

/-- For the cyclic permutation the product is the variable of one word. -/
theorem cycleProduct_finRotate {n : ℕ} (w : Fin (n + 1) → List I) :
    cycleProduct odd (finRotate (n + 1)) w = word odd (List.ofFn w).flatten := by
  induction n with
  | zero =>
    have h : finRotate (0 + 1) = Perm.decomposeFin.symm (0, 1) := Equiv.ext fun s =>
      Subsingleton.elim (α := Fin 1) _ _
    rw [h, cycleProduct_fixed]
    simp [cycleProduct]
  | succ n ih =>
    have h1 : (finRotate (n + 1)).symm 0 = Fin.last n := (Equiv.symm_apply_eq _).mpr finRotate_last.symm
    have h2 : ∑ x with x ≤ Fin.last n, deg odd (Fin.tail w x) = deg odd (List.ofFn (Fin.tail w)).flatten := by
      rw [Finset.filter_true_of_mem fun x _ => Fin.le_last x, deg_flatten]
    have h3 : (List.ofFn (Function.update (Fin.tail w) (Fin.last n) (Fin.tail w (Fin.last n) ++ w 0))).flatten =
        (List.ofFn (Fin.tail w)).flatten ++ w 0 := by
      rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append, List.flatten_append,
        List.flatten_append, Function.update_self]
      simp
    rw [finRotate_succ_eq_decomposeFin, show (1 : Fin (n + 1 + 1)) = Fin.succ 0 from rfl, cycleProduct_succ, ih, h1, h2,
      h3, (word_cyclic odd).append, smul_smul, mul_comm (deg odd (w 0)), Pairing.Koszul.negOne_sq, one_smul,
      List.ofFn_succ (f := w), List.flatten_cons]
    rfl

/-- **The cyclic permutation of single letters gives one word.** -/
theorem cycleProduct_rotate {n : ℕ} (i : Fin (n + 1) → I) :
    cycleProduct odd (finRotate (n + 1)) (fun s => [i s]) = word odd (List.ofFn i) := by
  have h {n : ℕ} (i : Fin n → I) : (List.ofFn fun s => [i s]).flatten = List.ofFn i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.ofFn_succ, List.flatten_cons, ih, List.ofFn_succ, List.singleton_append]
  rw [cycleProduct_finRotate, h]

/-- **The parity of a product of words** along the cycles of a permutation. -/
theorem cycleProduct_hom {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) :
    Hom odd (∑ s, deg odd (w s)) (cycleProduct odd π w) := by
  induction r with
  | zero =>
    rw [cycleProduct, Finset.univ_eq_empty, Finset.sum_empty, ← map_one (algebraMap ℂ (Str odd))]
    exact Hom.scalar 1
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    refine Fin.cases ?_ (fun u => ?_) p
    · rw [cycleProduct_fixed, Fin.sum_univ_succ]
      exact (Hom.word _).mul (ih e _)
    · rw [cycleProduct_succ]
      refine Hom.smul _ ?_
      have h1 (t : Fin r) : deg odd (Function.update (Fin.tail w) (e.symm u) (Fin.tail w (e.symm u) ++ w 0) t) =
          deg odd (w t.succ) + if t = e.symm u then deg odd (w 0) else 0 := by
        by_cases ht : t = e.symm u
        · subst ht
          rw [Function.update_self, deg_append, ite_eq_left rfl]
          rfl
        · rw [Function.update_of_ne ht, ite_eq_right ht, add_zero]
          rfl
      have h2 := ih e (Function.update (Fin.tail w) (e.symm u) (Fin.tail w (e.symm u) ++ w 0))
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
      rwa [Fin.sum_univ_succ, add_comm]

end Rotate

/-! ## The cycles of a permutation -/

/-- **Every permutation becomes a cyclic permutation next to a permutation of the remaining letters**, if the letters
are numbered in another way. -/
theorem exists_cycle {k : ℕ} (π : Perm (Fin (k + 1))) : ∃ (m k' : ℕ) (ρ : Fin (k + 1) ≃ Fin (m + 1 + k'))
    (π' : Perm (Fin k')), ρ.permCongr π = sideBySide (finRotate (m + 1)) π' := by
  obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod π 0 = m + 1 := Nat.exists_eq_add_one.mpr
    (Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts 0))
  -- the cycle which contains the first letter
  let f : Fin (m + 1) → Fin (k + 1) := fun j => π^[j] 0
  have hf : Function.Injective f := fun i j h => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
    (by rw [hm]; exact i.isLt) (by rw [hm]; exact j.isLt) h)
  have h1 (j : Fin (m + 1)) : π (f j) = f (finRotate (m + 1) j) := by
    refine (Function.iterate_succ_apply' π j 0).symm.trans ?_
    change _ = π^[((finRotate (m + 1) j : Fin (m + 1)) : ℕ)] 0
    rw [coe_finRotate]
    split_ifs with h
    · subst h
      have h2 := Function.iterate_minimalPeriod (f := π) (x := 0)
      rwa [hm] at h2
    · rfl
  have h2 (x) : π x ∈ (Set.range f)ᶜ ↔ x ∈ (Set.range f)ᶜ := by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      refine ⟨(finRotate (m + 1)).symm j, π.injective ?_⟩
      rw [h1, Equiv.apply_symm_apply, hj]
    · rintro ⟨j, rfl⟩
      exact ⟨_, (h1 j).symm⟩
  let g : Fin (Fintype.card ↥(Set.range f)ᶜ) ≃ ↥(Set.range f)ᶜ := (Fintype.equivFin _).symm
  let ρ := (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.ofInjective f hf) g).trans
    (Equiv.Set.sumCompl (Set.range f)))).symm
  have h3 (s) : ρ.symm (Fin.castAdd _ s) = f s := by simp [ρ]
  have h4 (s) : ρ.symm (Fin.natAdd _ s) = (g s).1 := by simp [ρ]
  refine ⟨m, _, ρ, g.symm.permCongr (π.subtypePerm h2), eq_sideBySide _ _ (fun s => ?_) fun s => ?_⟩
  · rw [Equiv.permCongr_apply, h3, h1, ← h3, Equiv.apply_symm_apply]
  · rw [Equiv.permCongr_apply, h4, ← Equiv.eq_symm_apply, h4, Equiv.permCongr_apply, Equiv.apply_symm_apply,
      Equiv.symm_symm]
    rfl

/-! ## Signs -/

section Signs

variable {m k : ℕ}

/-- A product of signs, which are `-1` at the places `j` with `q j`, if `p` holds. -/
theorem prod_sign {J : Type*} [Fintype J] (p : Prop) (q : J → Prop) [Decidable p] [DecidablePred q] :
    ∏ j, (if p ∧ q j then (-1 : ℂ) else 1) = (-1) ^ ((if p then 1 else 0) * (Finset.univ.filter q).card) := by
  by_cases hp : p
  · simp [hp, Finset.prod_ite]
  · simp [hp]

/-- **The sign of Koszul if the letters of the second list are written in another order.** -/
theorem letterSign_renumberSecond {k' : ℕ} (s : Finset (Fin (m + k))) (ρ : Fin k ≃ Fin k') :
    letterSign s (renumberSecond m ρ) = letterSign (Finset.univ.filter fun j => Fin.natAdd m j ∈ s) ρ := by
  rw [letterSign, letterSign, Fin.prod_univ_add, Finset.prod_eq_one, one_mul]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_add, Finset.prod_eq_one, one_mul]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [renumberSecond_right, natAdd_lt_natAdd, Finset.mem_filter, Finset.mem_univ, true_and]
    · exact fun j _ => ite_eq_right (castAdd_lt_natAdd j i).not_gt
  · intro i _
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with h h'
    · refine absurd h'.1 ?_
      induction j using Fin.addCases with
      | left j =>
        rw [renumberSecond_left, renumberSecond_left]
        exact h.not_gt
      | right j =>
        rw [renumberSecond_left, renumberSecond_right]
        exact (castAdd_lt_natAdd _ _).not_gt
    · rfl
    · rfl

/-- **The sign of Koszul for the exchange of two lists of letters.** -/
theorem letterSign_flip (s : Finset (Fin (m + k))) : letterSign s (finAddFlip : Fin (m + k) ≃ Fin (k + m)) =
    (-1) ^ ((Finset.univ.filter fun i => Fin.castAdd k i ∈ s).card *
      (Finset.univ.filter fun j => Fin.natAdd m j ∈ s).card) := by
  have h (i : Fin m) : ∏ j, (if Fin.castAdd k i < j then (if finAddFlip j < finAddFlip (Fin.castAdd k i) ∧
      Fin.castAdd k i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1) else 1) =
        (-1) ^ ((if Fin.castAdd k i ∈ s then 1 else 0) * (Finset.univ.filter fun j => Fin.natAdd m j ∈ s).card) := by
    rw [Fin.prod_univ_add, Finset.prod_eq_one, one_mul]
    · refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) (prod_sign _ _)
      rw [ite_eq_left (castAdd_lt_natAdd i j), finAddFlip_apply_natAdd, finAddFlip_apply_castAdd]
      exact if_congr (and_iff_right (castAdd_lt_natAdd j i)) rfl rfl
    · intro j _
      split_ifs with h h'
      · refine absurd h'.1 ?_
        rw [finAddFlip_apply_castAdd, finAddFlip_apply_castAdd, natAdd_lt_natAdd]
        exact (castAdd_lt_castAdd.mp h).not_gt
      · rfl
      · rfl
  rw [letterSign, Fin.prod_univ_add, Finset.prod_congr rfl fun i _ => h i, Finset.prod_pow_eq_pow_sum,
    ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
  refine (congrArg (_ * ·) (Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_)).trans (mul_one _)
  split_ifs with h h'
  · refine absurd h'.1 ?_
    induction j using Fin.addCases with
    | left j => exact absurd h (castAdd_lt_natAdd _ _).not_gt
    | right j =>
      rw [finAddFlip_apply_natAdd, finAddFlip_apply_natAdd, castAdd_lt_castAdd]
      exact (natAdd_lt_natAdd.mp h).not_gt
  · rfl
  · rfl

/-- **The sign of Koszul if the first letter is moved to the end.** -/
theorem letterSign_rotate {n : ℕ} (s : Finset (Fin (n + 1))) : letterSign s (finRotate (n + 1)).symm =
    (-1) ^ ((if (0 : Fin (n + 1)) ∈ s then 1 else 0) * (Finset.univ.filter fun j : Fin n => j.succ ∈ s).card) := by
  have h0 : (finRotate (n + 1)).symm 0 = Fin.last n := (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  have h1 (j : Fin n) : (finRotate (n + 1)).symm j.succ = j.castSucc := (Equiv.symm_apply_eq _).mpr (by
    rw [finRotate_apply, Fin.coeSucc_eq_succ])
  rw [letterSign, Fin.prod_univ_succ, Fin.prod_univ_succ, ite_eq_right (lt_irrefl _), one_mul]
  refine (congrArg₂ (· * ·) (Eq.trans (Finset.prod_congr rfl fun j _ => ?_) (prod_sign _ _))
    (Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_)).trans (mul_one _)
  · rw [ite_eq_left (Fin.succ_pos j), h0, h1]
    exact if_congr (and_iff_right (Fin.castSucc_lt_last j)) rfl rfl
  · split_ifs with h h'
    · refine absurd h'.1 ?_
      induction j using Fin.cases with
      | zero => exact absurd h (Fin.not_lt_zero _)
      | succ j =>
        rw [h1, h1]
        exact fun h2 => (Fin.succ_lt_succ_iff.mp h).not_gt (Fin.castSucc_lt_castSucc_iff.mp h2)
    · rfl
    · rfl

end Signs

end HTProof.Strings
end

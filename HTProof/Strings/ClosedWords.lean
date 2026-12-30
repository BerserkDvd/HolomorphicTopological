module

public import HTProof.Strings.LetterMaps
public import HTProof.Strings.WordBasis

/-!
# Closed words in letters with rows and columns of several types

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. Every letter `i` is a matrix whose rows have
indices of the type `src i` and whose columns have indices of the type `tgt i` (`Types`). A product of letters is
defined if the type of the columns of each letter is the type of the rows of the next one (`Types.IsPath`), and it has
a trace if the word is closed (`Types.IsClosed`).

* `closed_words`: let `π` be a permutation of the letters `i s` such that the columns of `i s` have the type of the rows
  of `i (π s)` (`Types.Closed`). Then `cycleProduct π` is, up to a sign, a product of closed words, one for every cycle.
* `exists_permutation`: conversely every product of closed words has this form.

In `closed_words_alone` and `exists_permutation_alone` certain letters, given by a set `S`, are words of their own.
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Point (par)
open scoped Classical

/-- **The types of the indices.** The letter `i` is a matrix with rows of the type `src i` and columns of the type
`tgt i`. -/
structure Types (I A : Type) where
  /-- The type of the rows. -/
  src : I → A
  /-- The type of the columns. -/
  tgt : I → A

namespace Types

variable {I A : Type} (q : Types I A)

/-- The letters of the word can be multiplied, the rows of the product have the type `a` and its columns the type `b`.
The empty word stands for unit matrices. -/
def IsPath : A → List I → A → Prop
  | a, [], b => a = b
  | a, i :: w, b => q.src i = a ∧ IsPath (q.tgt i) w b

/-- **A closed word**: the product of its letters is a square matrix, and it is not empty. -/
def IsClosed (w : List I) : Prop := w ≠ [] ∧ ∃ a, q.IsPath a w a

/-- The next letter `i (π s)` can be multiplied to `i s` from the right. -/
def Closed {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)) : Prop := ∀ s, q.tgt (i s) = q.src (i (π s))

variable {q}

theorem isPath_append {a b : A} {u v : List I} :
    q.IsPath a (u ++ v) b ↔ ∃ c, q.IsPath a u c ∧ q.IsPath c v b := by
  induction u generalizing a with
  | nil => simp [IsPath]
  | cons i u ih => simp only [List.cons_append, IsPath, ih, and_assoc, exists_and_left]

theorem Closed.symm {k : ℕ} {i : Fin k → I} {π : Perm (Fin k)} (h : q.Closed i π) (s : Fin k) :
    q.tgt (i (π.symm s)) = q.src (i s) := by rw [h, Equiv.apply_symm_apply]

end Types

variable {I A : Type} (odd : I → Bool) (q : Types I A)

theorem wordProduct_mul_sign {L : List (List I)} (w : List I) (z : ℂ) :
    word odd w * z • wordProduct odd L = z • wordProduct odd (w :: L) := by
  rw [mul_smul_comm, wordProduct_cons]

/-- A product of words along the cycles of a permutation is a product of closed words, one for every cycle, if the
words are paths from `x s` to `x (π s)`. If the words with a letter in the set `S` have only this letter and are fixed
by the permutation, the closed words with a letter in `S` have only this letter. -/
theorem cycleProduct_closed_alone (S : I → Prop) {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) (x : Fin r → A)
    (hw : ∀ s, w s ≠ [] ∧ q.IsPath (x s) (w s) (x (π s)))
    (hS : ∀ s, (∃ j ∈ w s, S j) → π s = s ∧ (w s).length = 1) : ∃ (L : List (List I)) (n : ℕ),
      (∀ u ∈ L, q.IsClosed u) ∧ L.length = cycleCount π ∧ (L.map (deg odd)).sum = ∑ s, deg odd (w s) ∧
        (∀ u ∈ L, ∀ j ∈ u, ∃ s, j ∈ w s) ∧ cycleProduct odd π w = (-1 : ℂ) ^ n • wordProduct odd L ∧
          ∀ u ∈ L, (∃ j ∈ u, S j) → u.length = 1 := by
  induction r with
  | zero => exact ⟨[], 0, by simp, by simp [cycleCount], by simp, by simp, by simp [cycleProduct], by simp⟩
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    revert hw hS
    refine Fin.cases (fun hw hS => ?_) (fun u hw hS => ?_) p
    · obtain ⟨L, n, h1, h2, h3, h5, h4, h6⟩ := ih e (Fin.tail w) (Fin.tail x) (fun s => by
        have h := hw s.succ
        rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self] at h
        exact h) fun s h7 => by
          have h := hS s.succ h7
          rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self] at h
          exact ⟨Fin.succ_injective _ h.1, h.2⟩
      refine ⟨w 0 :: L, n, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro u (_ | ⟨_, hu⟩)
        · have h := hw 0
          rw [Perm.decomposeFin_symm_apply_zero] at h
          exact ⟨h.1, _, h.2⟩
        · exact h1 u hu
      · rw [cycleCount_fixed, List.length_cons, h2]
      · rw [List.map_cons, List.sum_cons, h3, Fin.sum_univ_succ]
        rfl
      · rintro u (_ | ⟨_, hu⟩) j hj
        · exact ⟨0, hj⟩
        · obtain ⟨s, hs⟩ := h5 u hu j hj
          exact ⟨s.succ, hs⟩
      · rw [cycleProduct_fixed, h4, wordProduct_mul_sign]
      · rintro u (_ | ⟨_, hu⟩) h7
        · exact (hS 0 h7).2
        · exact h6 u hu h7
    · let s := e.symm u
      have hs : e s = u := e.apply_symm_apply u
      have h0 := hw 0
      rw [Perm.decomposeFin_symm_apply_zero] at h0
      -- the two words which are joined have no letter in `S`
      have h8 : ¬∃ j ∈ w 0, S j := fun h => by
        have h9 := (hS 0 h).1
        rw [Perm.decomposeFin_symm_apply_zero] at h9
        exact Fin.succ_ne_zero _ h9
      have h9 : ¬∃ j ∈ Fin.tail w s, S j := fun h => by
        have h9 := (hS s.succ h).1
        rw [Perm.decomposeFin_symm_apply_succ, hs, Equiv.swap_apply_right] at h9
        exact Fin.succ_ne_zero _ h9.symm
      obtain ⟨L, n, h1, h2, h3, h6, h4, h10⟩ := ih e (Function.update (Fin.tail w) s (Fin.tail w s ++ w 0)) (Fin.tail x)
        (fun t => by
          have h := hw t.succ
          rw [Perm.decomposeFin_symm_apply_succ] at h
          by_cases ht : t = s
          · subst ht
            rw [Function.update_self]
            rw [hs, Equiv.swap_apply_right] at h
            refine ⟨fun h5 => h.1 (List.append_eq_nil_iff.mp h5).1, Types.isPath_append.mpr ⟨_, h.2, ?_⟩⟩
            rw [hs]
            exact h0.2
          · rw [Function.update_of_ne ht]
            have hu : (e t).succ ≠ u.succ := fun h5 => ht (e.injective ((Fin.succ_injective _ h5).trans hs.symm))
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hu] at h
            exact h) fun t h11 => by
          by_cases ht : t = s
          · subst ht
            rw [Function.update_self] at h11
            obtain ⟨j, hj, hj'⟩ := h11
            exact ((List.mem_append.mp hj).elim (fun h => h9 ⟨j, h, hj'⟩) fun h => h8 ⟨j, h, hj'⟩).elim
          · rw [Function.update_of_ne ht] at h11 ⊢
            have h := hS t.succ h11
            have hu : (e t).succ ≠ u.succ := fun h5 => ht (e.injective ((Fin.succ_injective _ h5).trans hs.symm))
            rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hu] at h
            exact ⟨Fin.succ_injective _ h.1, h.2⟩
      refine ⟨L, deg odd (w 0) * ∑ x with x ≤ s, deg odd (Fin.tail w x) + n, h1, ?_, ?_, ?_, ?_, h10⟩
      · rw [cycleCount_succ, h2]
      · rw [h3, Fin.sum_univ_succ]
        have h5 (t : Fin r) : deg odd (Function.update (Fin.tail w) s (Fin.tail w s ++ w 0) t) =
            deg odd (w t.succ) + if t = s then deg odd (w 0) else 0 := by
          by_cases ht : t = s
          · subst ht
            rw [Function.update_self, deg_append, ite_eq_left rfl]
            rfl
          · rw [Function.update_of_ne ht, ite_eq_right ht, add_zero]
            rfl
        simp only [h5, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact add_comm _ _
      · intro u' hu j hj
        obtain ⟨t, ht⟩ := h6 u' hu j hj
        by_cases h7 : t = s
        · subst h7
          rw [Function.update_self] at ht
          exact (List.mem_append.mp ht).elim (fun h => ⟨_, h⟩) fun h => ⟨0, h⟩
        · rw [Function.update_of_ne h7] at ht
          exact ⟨t.succ, ht⟩
      · rw [cycleProduct_succ, h4, smul_smul, ← pow_add]

/-- A product of words along the cycles of a permutation is a product of closed words, one for every cycle, if the
words are paths from `x s` to `x (π s)`. -/
theorem cycleProduct_closed {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) (x : Fin r → A)
    (hw : ∀ s, w s ≠ [] ∧ q.IsPath (x s) (w s) (x (π s))) : ∃ (L : List (List I)) (n : ℕ),
      (∀ u ∈ L, q.IsClosed u) ∧ L.length = cycleCount π ∧ (L.map (deg odd)).sum = ∑ s, deg odd (w s) ∧
        (∀ u ∈ L, ∀ j ∈ u, ∃ s, j ∈ w s) ∧ cycleProduct odd π w = (-1 : ℂ) ^ n • wordProduct odd L := by
  obtain ⟨L, n, h1, h2, h3, h4, h5, -⟩ := cycleProduct_closed_alone odd q (fun _ => False) π w x hw fun _ h =>
    (h.choose_spec.2).elim
  exact ⟨L, n, h1, h2, h3, h4, h5⟩

/-- **The words along the cycles of a permutation of the letters**, if the letters in a set `S` are fixed by the
permutation. Then a closed word with a letter in `S` has only this letter. -/
theorem closed_words_alone (S : I → Prop) {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)) (h : q.Closed i π)
    (hS : ∀ s, S (i s) → π s = s) :
    ∃ (L : List (List I)) (n : ℕ), (∀ u ∈ L, q.IsClosed u) ∧ L.length = cycleCount π ∧
      (L.map (deg odd)).sum = ∑ s, par odd (i s) ∧ (∀ u ∈ L, ∀ j ∈ u, ∃ s, j = i s) ∧
        cycleProduct odd π (fun s => [i s]) = (-1 : ℂ) ^ n • wordProduct odd L ∧
          ∀ u ∈ L, (∃ j ∈ u, S j) → u.length = 1 := by
  have h' := cycleProduct_closed_alone odd q S π (fun s => [i s]) (fun s => q.src (i s)) (fun s =>
    ⟨List.cons_ne_nil _ _, rfl, h s⟩) fun s ⟨j, hj, hj'⟩ =>
      ⟨hS s (List.mem_singleton.mp hj ▸ hj'), List.length_singleton⟩
  simpa using h'

/-- **The words along the cycles of a permutation of the letters are closed**, if the types of the rows and the columns
fit together. -/
theorem closed_words {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)) (h : q.Closed i π) :
    ∃ (L : List (List I)) (n : ℕ), (∀ u ∈ L, q.IsClosed u) ∧ L.length = cycleCount π ∧
      (L.map (deg odd)).sum = ∑ s, par odd (i s) ∧ (∀ u ∈ L, ∀ j ∈ u, ∃ s, j = i s) ∧
        cycleProduct odd π (fun s => [i s]) = (-1 : ℂ) ^ n • wordProduct odd L := by
  have h' := cycleProduct_closed odd q π (fun s => [i s]) (fun s => q.src (i s)) fun s =>
    ⟨List.cons_ne_nil _ _, rfl, h s⟩
  simpa using h'

/-! ## The permutation for given words -/

/-- For the unit permutation every word is a cycle. -/
theorem cycleProduct_one {r : ℕ} (w : Fin r → List I) :
    cycleProduct odd 1 w = wordProduct odd (List.ofFn w) := by
  induction r with
  | zero => simp [cycleProduct]
  | succ r ih =>
    have h : (1 : Perm (Fin (r + 1))) = Perm.decomposeFin.symm (0, 1) := by
      rw [Perm.decomposeFin_symm_of_one, Equiv.swap_self]
      rfl
    rw [h, cycleProduct_fixed, ih, List.ofFn_succ, wordProduct_cons]
    rfl

theorem cycleCount_one (r : ℕ) : cycleCount (1 : Perm (Fin r)) = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : (1 : Perm (Fin (r + 1))) = Perm.decomposeFin.symm (0, 1) := by
      rw [Perm.decomposeFin_symm_of_one, Equiv.swap_self]
      rfl
    rw [h, cycleCount_fixed, ih]

/-- Words which are paths from `x s` to `x (π s)` can be divided into their letters. If the words with a letter in the
set `S` have only this letter and are fixed by the permutation, the letters in `S` are fixed by the permutation of the
letters. -/
theorem exists_letters_alone (S : I → Prop) {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) (x : Fin r → A)
    (hw : ∀ s, w s ≠ [] ∧ q.IsPath (x s) (w s) (x (π s)))
    (hS : ∀ s, (∃ j ∈ w s, S j) → π s = s ∧ (w s).length = 1) :
    ∃ (k : ℕ) (i : Fin k → I) (π' : Perm (Fin k)) (n : ℕ), q.Closed i π' ∧ k = ∑ s, (w s).length ∧
      cycleCount π' = cycleCount π ∧ ∑ s, par odd (i s) = ∑ s, deg odd (w s) ∧ (∀ s, ∃ t, i s ∈ w t) ∧
        cycleProduct odd π w = (-1 : ℂ) ^ n • (cycleProduct odd π' fun s => [i s]) ∧ ∀ s, S (i s) → π' s = s := by
  -- induction on the number of the letters which are not the last ones of their words
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ s, ((w s).length - 1) := ⟨_, rfl⟩
  induction N generalizing r with
  | zero =>
    have h1 (s : Fin r) : ∃ i, w s = [i] := by
      have h2 := (Finset.sum_eq_zero_iff.mp hN.symm) s (Finset.mem_univ s)
      have h3 := List.length_pos_iff.mpr (hw s).1
      exact List.length_eq_one_iff.mp (by omega)
    choose i hi using h1
    have h4 : w = fun s => [i s] := funext hi
    subst h4
    refine ⟨r, i, π, 0, fun s => ?_, by simp, rfl, by simp, fun s => ⟨s, List.mem_singleton.mpr rfl⟩,
      by rw [pow_zero, one_smul], fun s h => (hS s ⟨_, List.mem_singleton.mpr rfl, h⟩).1⟩
    exact (hw s).2.2.trans (hw (π s)).2.1.symm
  | succ N ih =>
    obtain ⟨s, hs⟩ : ∃ s, 2 ≤ (w s).length := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun s _ => by have := h s; omega] at hN
      omega
    -- the last letter of the word `w s` becomes a word
    obtain ⟨u, j, hu⟩ := List.eq_nil_or_concat' (w s) |>.resolve_left (hw s).1
    have hu0 : u ≠ [] := by
      rintro rfl
      rw [hu] at hs
      simp at hs
    obtain ⟨c, hc1, hc2⟩ := Types.isPath_append.mp (hu ▸ (hw s).2)
    let v := Function.update w s u
    have hv (t : Fin r) : v t = if t = s then u else w t := Function.update_apply _ _ _ _
    -- the word which is divided has no letter in `S`
    have h10 : ¬∃ j ∈ w s, S j := fun h => by have := (hS s h).2; omega
    obtain ⟨k, i, π', n, h1, h2, h3, h4, h9, h5, h11⟩ := ih (Perm.decomposeFin.symm ((π s).succ, π))
      (Fin.cons [j] v) (Fin.cons c x) (fun t => by
        refine Fin.cases ?_ (fun t => ?_) t
        · rw [Perm.decomposeFin_symm_apply_zero, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ]
          exact ⟨List.cons_ne_nil _ _, hc2⟩
        · rw [Perm.decomposeFin_symm_apply_succ, Fin.cons_succ, Fin.cons_succ, hv]
          by_cases ht : t = s
          · subst ht
            rw [ite_eq_left rfl, Equiv.swap_apply_right, Fin.cons_zero]
            exact ⟨hu0, hc1⟩
          · have h6 : (π t).succ ≠ (π s).succ := fun h => ht (π.injective (Fin.succ_injective _ h))
            rw [ite_eq_right ht, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h6, Fin.cons_succ]
            exact hw t)
      (fun t => by
        refine Fin.cases (fun h => ?_) (fun t h => ?_) t
        · obtain ⟨i, hi, hi'⟩ := h
          rw [Fin.cons_zero, List.mem_singleton] at hi
          refine absurd ⟨i, ?_, hi'⟩ h10
          rw [hi, hu]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · rw [Fin.cons_succ, hv] at h
          by_cases ht : t = s
          · subst ht
            rw [ite_eq_left rfl] at h
            obtain ⟨i, hi, hi'⟩ := h
            exact absurd ⟨i, hu ▸ List.mem_append_left _ hi, hi'⟩ h10
          · rw [ite_eq_right ht] at h
            have h12 := hS t h
            have h6 : (π t).succ ≠ (π s).succ := fun h => ht (π.injective (Fin.succ_injective _ h))
            rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h6, h12.1,
              Fin.cons_succ, hv, ite_eq_right ht]
            exact ⟨rfl, h12.2⟩)
      (by
        have h6 (t : Fin r) : (w t).length - 1 = ((v t).length - 1) + if t = s then 1 else 0 := by
          rw [hv]
          split_ifs with ht
          · subst ht
            have := List.length_pos_iff.mpr hu0
            rw [hu, List.length_append, List.length_singleton]
            omega
          · rw [add_zero]
        rw [Finset.sum_congr rfl fun t _ => h6 t, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ s)] at hN
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, List.length_singleton]
        omega)
    have h6 : cycleProduct odd (Perm.decomposeFin.symm ((π s).succ, π)) (Fin.cons [j] v) =
        (-1 : ℂ) ^ (deg odd [j] * ∑ t with t ≤ s, deg odd (v t)) • cycleProduct odd π w := by
      rw [cycleProduct_succ, Equiv.symm_apply_apply, Fin.cons_zero, Fin.tail_cons]
      congr 2
      funext t
      by_cases ht : t = s
      · subst ht
        rw [Function.update_self, hv, ite_eq_left rfl, hu]
      · rw [Function.update_of_ne ht, hv, ite_eq_right ht]
    have h7 {M : Type} [AddCommMonoid M] (F : List I → M) (hF : F (u ++ [j]) = F u + F [j]) :
        ∑ t, F ((Fin.cons [j] v : Fin (r + 1) → List I) t) = ∑ t, F (w t) := by
      have h8 (t : Fin r) : F (w t) = F (v t) + if t = s then F [j] else 0 := by
        rw [hv]
        split_ifs with ht
        · subst ht
          rw [hu, hF]
        · rw [add_zero]
      rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun t _ => h8 t, Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s), add_comm]
      rfl
    refine ⟨k, i, π', deg odd [j] * ∑ t with t ≤ s, deg odd (v t) + n, h1, ?_, ?_, ?_, fun z => ?_, ?_, h11⟩
    · rw [h2, h7 List.length (by simp)]
    · rw [h3, cycleCount_succ]
    · rw [h4, h7 (deg odd) (deg_append odd _ _)]
    · obtain ⟨t, ht⟩ := h9 z
      revert ht
      refine Fin.cases (fun ht => ⟨s, ?_⟩) (fun t ht => ⟨t, ?_⟩) t
      · rw [hu]
        exact List.mem_append_right _ ht
      · rw [Fin.cons_succ, hv] at ht
        split_ifs at ht with h10
        · subst h10
          rw [hu]
          exact List.mem_append_left _ ht
        · exact ht
    · rw [pow_add, mul_smul, ← h5, h6, smul_smul, Pairing.Koszul.negOne_sq, one_smul]

/-- Words which are paths from `x s` to `x (π s)` can be divided into their letters. -/
theorem exists_letters {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) (x : Fin r → A)
    (hw : ∀ s, w s ≠ [] ∧ q.IsPath (x s) (w s) (x (π s))) :
    ∃ (k : ℕ) (i : Fin k → I) (π' : Perm (Fin k)) (n : ℕ), q.Closed i π' ∧ k = ∑ s, (w s).length ∧
      cycleCount π' = cycleCount π ∧ ∑ s, par odd (i s) = ∑ s, deg odd (w s) ∧ (∀ s, ∃ t, i s ∈ w t) ∧
        cycleProduct odd π w = (-1 : ℂ) ^ n • cycleProduct odd π' fun s => [i s] := by
  obtain ⟨k, i, π', n, h1, h2, h3, h4, h5, h6, -⟩ := exists_letters_alone odd q (fun _ => False) π w x hw fun _ h =>
    (h.choose_spec.2).elim
  exact ⟨k, i, π', n, h1, h2, h3, h4, h5, h6⟩

/-- **Every product of closed words** is, up to a sign, the product along the cycles of a permutation of their
letters. If the words with a letter in the set `S` have only this letter, the letters in `S` are fixed by the
permutation. -/
theorem exists_permutation_alone (S : I → Prop) (L : List (List I)) (hL : ∀ w ∈ L, q.IsClosed w)
    (hS : ∀ w ∈ L, (∃ j ∈ w, S j) → w.length = 1) :
    ∃ (k : ℕ) (i : Fin k → I) (π : Perm (Fin k)) (n : ℕ), q.Closed i π ∧ k = (L.map List.length).sum ∧
      cycleCount π = L.length ∧ ∑ s, par odd (i s) = (L.map (deg odd)).sum ∧ (∀ s, ∃ w ∈ L, i s ∈ w) ∧
        wordProduct odd L = (-1 : ℂ) ^ n • (cycleProduct odd π fun s => [i s]) ∧ ∀ s, S (i s) → π s = s := by
  have hw (s : Fin L.length) := hL (L.get s) (List.get_mem L s)
  choose h0 x hx using hw
  obtain ⟨k, i, π, n, h1, h2, h3, h4, h7, h5, h8⟩ := exists_letters_alone odd q S 1 L.get x (fun s => ⟨h0 s, hx s⟩)
    fun s h => ⟨rfl, hS _ (List.get_mem L s) h⟩
  have h6 {M : Type} [AddCommMonoid M] (F : List I → M) : ∑ s, F (L.get s) = (L.map F).sum := by
    rw [← List.sum_ofFn, show (fun s => F (L.get s)) = F ∘ L.get from rfl, ← List.map_ofFn, List.ofFn_get]
  refine ⟨k, i, π, n, h1, h2.trans (h6 _), h3.trans (cycleCount_one _), h4.trans (h6 _), fun s => ?_, ?_, h8⟩
  · obtain ⟨t, ht⟩ := h7 s
    exact ⟨_, List.get_mem L t, ht⟩
  rw [← h5, cycleProduct_one, List.ofFn_get]

/-- **Every product of closed words** is, up to a sign, the product along the cycles of a permutation of their
letters. -/
theorem exists_permutation (L : List (List I)) (hL : ∀ w ∈ L, q.IsClosed w) :
    ∃ (k : ℕ) (i : Fin k → I) (π : Perm (Fin k)) (n : ℕ), q.Closed i π ∧ k = (L.map List.length).sum ∧
      cycleCount π = L.length ∧ ∑ s, par odd (i s) = (L.map (deg odd)).sum ∧ (∀ s, ∃ w ∈ L, i s ∈ w) ∧
        wordProduct odd L = (-1 : ℂ) ^ n • cycleProduct odd π fun s => [i s] := by
  obtain ⟨k, i, π, n, h1, h2, h3, h4, h5, h6, -⟩ := exists_permutation_alone odd q (fun _ => False) L hL fun _ _ h =>
    (h.choose_spec.2).elim
  exact ⟨k, i, π, n, h1, h2, h3, h4, h5, h6⟩

end HTProof.Strings
end

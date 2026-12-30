module

public import HTProof.Strings.ClosedWords
public import HTProof.Strings.SurfaceGenus
public import HTProof.Strings.Stops

/-!
# The letters of each word

Layer A of `SPEC.md`, for section 8: no graph and no field appears here. By `closed_words` and `exists_permutation` the
products of closed words are the products along the cycles of the permutations of letters. Here is in addition the map
which gives for each letter the number of its word. So the letters in a set `S` can be counted for each word.

* `exists_permutation_map`: every product of closed words is, up to a sign, a product along the cycles of a permutation
  of its letters. The words are the fibres of a map which is constant along the cycles.
* `cycleProduct_closed_map`: conversely let letters or words be given which fit together along the cycles of a
  permutation. Their product along the cycles is, up to a sign, a product of closed words, one for every cycle, and a
  map gives for each of them its closed word.
* `exists_permutation_stops`, `closed_words_stops`: every word has at most one letter in `S` if and only if this holds
  for every cycle (`OneStop`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Strings

open Equiv (Perm)
open Point (par)
open scoped Classical

variable {I A : Type} (odd : I → Bool) (q : Types I A)

/-! ## The letters of given words -/

/-- Words which are paths from `x s` to `x (π s)` can be divided into their letters. The map `m` gives the word of each
letter. -/
theorem exists_letters_map {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) (x : Fin r → A)
    (hw : ∀ s, w s ≠ [] ∧ q.IsPath (x s) (w s) (x (π s))) :
    ∃ (k : ℕ) (i : Fin k → I) (π' : Perm (Fin k)) (n : ℕ) (m : Fin k → Fin r), q.Closed i π' ∧
      cycleCount π' = cycleCount π ∧ ∑ s, par odd (i s) = ∑ s, deg odd (w s) ∧ (∀ s, i s ∈ w (m s)) ∧
        cycleProduct odd π w = (-1 : ℂ) ^ n • (cycleProduct odd π' fun s => [i s]) ∧
          (∀ s, (Quot.mk _ (m (π' s)) : Quot fun x y => y = π x) = Quot.mk _ (m s)) ∧
            ∀ (S : I → Prop) (t : Fin r), (w t).countP S = Fintype.card {s // m s = t ∧ S (i s)} := by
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
    refine ⟨r, i, π, 0, id, fun s => ?_, rfl, by simp, fun s => List.mem_singleton.mpr rfl, by rw [pow_zero, one_smul],
      fun s => mk_next π s, fun S t => ?_⟩
    · exact (hw s).2.2.trans (hw (π s)).2.1.symm
    · rw [Fintype.card_subtype, List.countP_cons, List.countP_nil, zero_add]
      by_cases h : S (i t)
      · rw [Finset.card_eq_one.mpr ⟨t, ?_⟩]
        · simp [h]
        · ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h' => ⟨h', h' ▸ h⟩⟩
      · rw [Finset.card_eq_zero.mpr ?_]
        · simp [h]
        · ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, Finset.notMem_empty, iff_false, not_and]
          exact fun h' => h' ▸ h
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
    have h0 (t : Fin r) (ht : t ≠ s) : (π t).succ ≠ (π s).succ := fun h => ht (π.injective (Fin.succ_injective _ h))
    let π₁ := Perm.decomposeFin.symm ((π s).succ, π)
    have hπ0 : π₁ 0 = (π s).succ := Perm.decomposeFin_symm_apply_zero _ _
    have hπs (t : Fin r) : π₁ t.succ = if t = s then 0 else (π t).succ := by
      rw [Perm.decomposeFin_symm_apply_succ]
      split_ifs with ht
      · rw [ht, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (h0 t ht)]
    obtain ⟨k, i, π', n, m, h1, h3, h4, h9, h5, h10, h11⟩ := ih π₁ (Fin.cons [j] v) (Fin.cons c x) (fun t => by
        refine Fin.cases ?_ (fun t => ?_) t
        · rw [hπ0, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ]
          exact ⟨List.cons_ne_nil _ _, hc2⟩
        · rw [hπs, Fin.cons_succ, Fin.cons_succ, hv]
          by_cases ht : t = s
          · subst ht
            rw [ite_eq_left rfl, ite_eq_left rfl, Fin.cons_zero]
            exact ⟨hu0, hc1⟩
          · rw [ite_eq_right ht, ite_eq_right ht, Fin.cons_succ]
            exact hw t)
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
    have h6 : cycleProduct odd π₁ (Fin.cons [j] v) =
        (-1 : ℂ) ^ (deg odd [j] * ∑ t with t ≤ s, deg odd (v t)) • cycleProduct odd π w := by
      rw [cycleProduct_succ, Equiv.symm_apply_apply, Fin.cons_zero, Fin.tail_cons]
      congr 2
      funext t
      by_cases ht : t = s
      · subst ht
        rw [Function.update_self, hv, ite_eq_left rfl, hu]
      · rw [Function.update_of_ne ht, hv, ite_eq_right ht]
    -- the last letter belongs to the word `s`
    let g : Fin (r + 1) → Fin r := Fin.cons s id
    have hg0 : g 0 = s := rfl
    have hgs (t : Fin r) : g t.succ = t := rfl
    refine ⟨k, i, π', deg odd [j] * ∑ t with t ≤ s, deg odd (v t) + n, g ∘ m, h1, ?_, ?_, fun z => ?_, ?_, fun z => ?_,
      fun S t => ?_⟩
    · rw [h3, cycleCount_succ]
    · rw [h4]
      have h8 (t : Fin r) : deg odd (w t) = deg odd (v t) + if t = s then deg odd [j] else 0 := by
        rw [hv]
        split_ifs with ht
        · subst ht
          rw [hu, deg_append]
        · rw [add_zero]
      rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun t _ => h8 t, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ s), add_comm]
      rfl
    · have h12 := h9 z
      change i z ∈ w (g (m z))
      revert h12
      refine Fin.cases (fun ht => ?_) (fun t ht => ?_) (m z)
      · rw [hg0, hu]
        exact List.mem_append_right _ ht
      · rw [Fin.cons_succ, hv] at ht
        rw [hgs]
        split_ifs at ht with h13
        · subst h13
          rw [hu]
          exact List.mem_append_left _ ht
        · exact ht
    · rw [pow_add, mul_smul, ← h5, h6, smul_smul, Pairing.Koszul.negOne_sq, one_smul]
    · have h12 (a) : (Quot.mk _ (g (π₁ a)) : Quot fun x y => y = π x) = Quot.mk _ (g a) := by
        refine Fin.cases ?_ (fun t => ?_) a
        · rw [hπ0, hgs, hg0]
          exact mk_next π s
        · rw [hπs, hgs]
          split_ifs with ht
          · rw [hg0, ht]
          · rw [hgs]
            exact mk_next π t
      exact congrArg (Quot.lift (fun a => (Quot.mk _ (g a) : Quot fun x y => y = π x)) fun a b hab => by
        rw [hab, h12]) (h10 z)
    · have h12 (z) : g (m z) = t ↔ m z = t.succ ∨ m z = 0 ∧ t = s := by
        refine Fin.cases ?_ (fun a => ?_) (m z)
        · rw [hg0]
          simp [(Fin.succ_ne_zero t).symm, eq_comm]
        · rw [hgs]
          simp [Fin.succ_ne_zero a]
      have h13 : Fintype.card {z // (g ∘ m) z = t ∧ S (i z)} = Fintype.card {z // m z = t.succ ∧ S (i z)} +
          if t = s then Fintype.card {z // m z = 0 ∧ S (i z)} else 0 := by
        simp only [Fintype.card_subtype, Finset.card_filter, Function.comp_apply, h12]
        split_ifs with ht
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h14 : m z = 0
          · simp [h14, ht, (Fin.succ_ne_zero s).symm]
          · simp [h14]
        · simp [ht]
      rw [h13, ← h11 S t.succ, ← h11 S 0, Fin.cons_succ, Fin.cons_zero, hv]
      split_ifs with ht
      · rw [ht, hu, List.countP_append]
      · rw [add_zero]

/-- **Every product of closed words** is, up to a sign, the product along the cycles of a permutation of their letters.
The map `m` gives the word of each letter. Two letters in the same cycle are in the same word. -/
theorem exists_permutation_map (L : List (List I)) (hL : ∀ w ∈ L, q.IsClosed w) :
    ∃ (k : ℕ) (i : Fin k → I) (π : Perm (Fin k)) (n : ℕ) (m : Fin k → Fin L.length), q.Closed i π ∧
      cycleCount π = L.length ∧ ∑ s, par odd (i s) = (L.map (deg odd)).sum ∧ (∀ s, i s ∈ L.get (m s)) ∧
        wordProduct odd L = (-1 : ℂ) ^ n • (cycleProduct odd π fun s => [i s]) ∧ (∀ s, m (π s) = m s) ∧
          ∀ (S : I → Prop) (t : Fin L.length), (L.get t).countP S = Fintype.card {s // m s = t ∧ S (i s)} := by
  have hw (s : Fin L.length) := hL (L.get s) (List.get_mem L s)
  choose h0 x hx using hw
  obtain ⟨k, i, π, n, m, h1, h2, h3, h4, h5, h6, h7⟩ := exists_letters_map odd q 1 L.get x fun s => ⟨h0 s, hx s⟩
  refine ⟨k, i, π, n, m, h1, h2.trans (cycleCount_one _), h3.trans ?_, h4, ?_, fun s => ?_, h7⟩
  · rw [← List.sum_ofFn, show (fun s => deg odd (L.get s)) = deg odd ∘ L.get from rfl, ← List.map_ofFn, List.ofFn_get]
  · rw [← h5, cycleProduct_one, List.ofFn_get]
  · exact congrArg (Quot.lift id fun a b hab => (hab : b = a).symm) (h6 s)

/-- If every word has at most one letter in the set `S`, this holds for every cycle of the permutation. -/
theorem exists_permutation_stops (S : I → Prop) (L : List (List I)) (hL : ∀ w ∈ L, q.IsClosed w)
    (hS : ∀ w ∈ L, w.countP S ≤ 1) :
    ∃ (k : ℕ) (i : Fin k → I) (π : Perm (Fin k)) (n : ℕ), q.Closed i π ∧ cycleCount π = L.length ∧
      ∑ s, par odd (i s) = (L.map (deg odd)).sum ∧ (∀ s, ∃ w ∈ L, i s ∈ w) ∧
        wordProduct odd L = (-1 : ℂ) ^ n • (cycleProduct odd π fun s => [i s]) ∧ OneStop (fun s => S (i s)) π ∧
          stops (fun s => S (i s)) = (L.map fun w => w.countP S).sum := by
  obtain ⟨k, i, π, n, m, h1, h2, h3, h4, h5, h6, h7⟩ := exists_permutation_map odd q L hL
  refine ⟨k, i, π, n, h1, h2, h3, fun s => ⟨_, List.get_mem L (m s), h4 s⟩, h5, fun s s' hs hs' h => ?_, ?_⟩
  · have h8 : m s = m s' := congrArg (Quot.lift m fun a b hab => by rw [hab, h6]) h
    have h9 := (h7 S (m s')).symm.trans_le (hS _ (List.get_mem L _))
    have h10 := Fintype.card_le_one_iff_subsingleton.mp h9
    exact congrArg Subtype.val (h10.elim ⟨s, h8, hs⟩ ⟨s', rfl, hs'⟩)
  · have h8 : (L.map fun w => w.countP S).sum = ∑ t, (L.get t).countP S := by
      rw [← List.sum_ofFn, show (fun t => (L.get t).countP S) = (fun w : List I => w.countP S) ∘ L.get from rfl,
        ← List.map_ofFn, List.ofFn_get]
    rw [h8, Finset.sum_congr rfl fun t _ => h7 S t, ← Fintype.card_sigma]
    exact Fintype.card_congr ⟨fun s => ⟨m s.1, s.1, rfl, s.2⟩, fun x => ⟨x.2.1, x.2.2.2⟩, fun _ => rfl, fun x => by
      obtain ⟨t, s, rfl, hs⟩ := x
      rfl⟩

/-! ## The words of given letters -/

/-- A product of words along the cycles of a permutation is a product of closed words, one for every cycle, if the
words are paths from `x s` to `x (π s)`. The map `m` gives for each of the given words the closed word which contains
it. -/
theorem cycleProduct_closed_map {r : ℕ} (π : Perm (Fin r)) (w : Fin r → List I) (x : Fin r → A)
    (hw : ∀ s, w s ≠ [] ∧ q.IsPath (x s) (w s) (x (π s))) : ∃ (L : List (List I)) (n : ℕ) (m : Fin r → Fin L.length),
      (∀ u ∈ L, q.IsClosed u) ∧ L.length = cycleCount π ∧ (L.map (deg odd)).sum = ∑ s, deg odd (w s) ∧
        (∀ u ∈ L, ∀ j ∈ u, ∃ s, j ∈ w s) ∧ cycleProduct odd π w = (-1 : ℂ) ^ n • wordProduct odd L ∧
          (∀ s s', m s = m s' → (Quot.mk _ s : Quot fun x y => y = π x) = Quot.mk _ s') ∧
            ∀ (S : I → Prop) (t : Fin L.length), (L.get t).countP S = ∑ s, if m s = t then (w s).countP S else 0 := by
  induction r with
  | zero => exact ⟨[], 0, Fin.elim0, by simp, by simp [cycleCount], by simp, by simp, by simp [cycleProduct],
      fun s => s.elim0, fun _ t => t.elim0⟩
  | succ r ih =>
    obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
    revert hw
    refine Fin.cases (fun hw => ?_) (fun u hw => ?_) p
    · have hs (s : Fin r) : Perm.decomposeFin.symm (0, e) s.succ = (e s).succ := by
        rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
        rfl
      obtain ⟨L, n, m, h1, h2, h3, h5, h4, h6, h7⟩ := ih e (Fin.tail w) (Fin.tail x) fun s => by
        have h := hw s.succ
        rw [hs] at h
        exact h
      refine ⟨w 0 :: L, n, Fin.cons 0 fun s => (m s).succ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · refine Fin.cases (Fin.cases (fun _ => rfl) fun s' h => ?_) fun s => Fin.cases (fun h => ?_) fun s' h => ?_
        · exact absurd h.symm (Fin.succ_ne_zero _)
        · exact absurd h (Fin.succ_ne_zero _)
        · exact congrArg (Quot.map (rb := fun x y => y = Perm.decomposeFin.symm (0, e) x) Fin.succ fun a b hab => by
            rw [hab, hs]) (h6 s s' (Fin.succ_injective _ h))
      · intro S
        refine Fin.cases ?_ fun t => ?_
        · rw [Fin.sum_univ_succ]
          simp [Fin.succ_ne_zero]
        · rw [Fin.sum_univ_succ]
          have h8 : (0 : Fin (L.length + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
          simp only [Fin.cons_zero, Fin.cons_succ, h8, ite_false, zero_add]
          refine (h7 S t).trans (Finset.sum_congr rfl fun s _ => ?_)
          exact if_congr (Fin.succ_injective _).eq_iff.symm rfl rfl
    · let s₀ := e.symm u
      have hs₀ : e s₀ = u := e.apply_symm_apply u
      have h0 := hw 0
      rw [Perm.decomposeFin_symm_apply_zero] at h0
      have hs (t : Fin r) : Perm.decomposeFin.symm (u.succ, e) t.succ = if t = s₀ then 0 else (e t).succ := by
        rw [Perm.decomposeFin_symm_apply_succ]
        split_ifs with ht
        · rw [ht, hs₀, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h5 =>
            ht (e.injective ((Fin.succ_injective _ h5).trans hs₀.symm))]
      let w' := Function.update (Fin.tail w) s₀ (Fin.tail w s₀ ++ w 0)
      have hw' {M : Type} [AddCommMonoid M] (F : List I → M) (hF : ∀ u v, F (u ++ v) = F u + F v) (t : Fin r) :
          F (w' t) = F (w t.succ) + if t = s₀ then F (w 0) else 0 := by
        by_cases ht : t = s₀
        · subst ht
          rw [ite_eq_left rfl, ← hF]
          exact congrArg F (Function.update_self _ _ _)
        · rw [ite_eq_right ht, add_zero]
          exact congrArg F (Function.update_of_ne ht _ _)
      obtain ⟨L, n, m, h1, h2, h3, h6, h4, h7, h8⟩ := ih e w' (Fin.tail x) fun t => by
          have h := hw t.succ
          rw [hs] at h
          by_cases ht : t = s₀
          · subst ht
            rw [ite_eq_left rfl] at h
            rw [show w' s₀ = Fin.tail w s₀ ++ w 0 from Function.update_self _ _ _]
            refine ⟨fun h5 => h.1 (List.append_eq_nil_iff.mp h5).1, Types.isPath_append.mpr ⟨_, h.2, ?_⟩⟩
            rw [hs₀]
            exact h0.2
          · rw [ite_eq_right ht] at h
            rw [show w' t = Fin.tail w t from Function.update_of_ne ht _ _]
            exact h
      refine ⟨L, deg odd (w 0) * ∑ x with x ≤ s₀, deg odd (Fin.tail w x) + n, Fin.cons (m s₀) m, h1, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      · rw [cycleCount_succ, h2]
      · rw [h3, Fin.sum_univ_succ, Finset.sum_congr rfl fun t _ => hw' (deg odd) (deg_append odd) t,
          Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), add_comm]
      · intro u' hu j hj
        obtain ⟨t, ht⟩ := h6 u' hu j hj
        by_cases h9 : t = s₀
        · subst h9
          rw [show w' s₀ = Fin.tail w s₀ ++ w 0 from Function.update_self _ _ _] at ht
          exact (List.mem_append.mp ht).elim (fun h => ⟨_, h⟩) fun h => ⟨0, h⟩
        · rw [show w' t = Fin.tail w t from Function.update_of_ne h9 _ _] at ht
          exact ⟨t.succ, ht⟩
      · rw [cycleProduct_succ, h4, smul_smul, ← pow_add]
      · -- the first word is in the closed word of `s₀`
        let π₁ := Perm.decomposeFin.symm (u.succ, e)
        have h9 : (Quot.mk _ 0 : Quot fun x y => y = π₁ x) = Quot.mk _ s₀.succ := by
          have h10 := mk_next π₁ s₀.succ
          rwa [hs, ite_eq_left rfl] at h10
        have h10 (a : Fin r) : (Quot.mk _ (e a).succ : Quot fun x y => y = π₁ x) = Quot.mk _ a.succ := by
          by_cases ha : a = s₀
          · rw [ha, hs₀, ← h9]
            have h11 := mk_next π₁ 0
            rwa [Perm.decomposeFin_symm_apply_zero] at h11
          · have h11 := mk_next π₁ a.succ
            rwa [hs, ite_eq_right ha] at h11
        have h11 (s s' : Fin r) (h : m s = m s') :
            (Quot.mk _ s.succ : Quot fun x y => y = π₁ x) = Quot.mk _ s'.succ :=
          congrArg (Quot.lift (fun a : Fin r => (Quot.mk _ a.succ : Quot fun x y => y = π₁ x)) fun a b hab => by
            rw [hab, h10]) (h7 s s' h)
        refine Fin.cases (Fin.cases (fun _ => rfl) fun s' h => ?_) fun s => Fin.cases (fun h => ?_) fun s' h => ?_
        · exact h9.trans (h11 _ _ h)
        · exact (h11 _ _ h).trans h9.symm
        · exact h11 _ _ h
      · intro S t
        have h9 (t' : Fin r) : (if m t' = t then (w' t').countP S else 0) =
            (if m t' = t then (w t'.succ).countP S else 0) +
              if t' = s₀ then if m s₀ = t then (w 0).countP S else 0 else 0 := by
          rw [hw' (fun w => w.countP S) fun u v => List.countP_append]
          by_cases ht : t' = s₀
          · subst ht
            split_ifs <;> simp
          · simp [ht]
        rw [h8 S t, Finset.sum_congr rfl fun t' _ => h9 t', Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ _), Fin.sum_univ_succ, add_comm]
        rfl

/-- **The words along the cycles of a permutation of the letters.** If every cycle has at most one letter in the set
`S`, this holds for every word. -/
theorem closed_words_stops (S : I → Prop) {k : ℕ} (i : Fin k → I) (π : Perm (Fin k)) (h : q.Closed i π)
    (hS : OneStop (fun s => S (i s)) π) :
    ∃ (L : List (List I)) (n : ℕ), (∀ u ∈ L, q.IsClosed u) ∧ L.length = cycleCount π ∧
      (L.map (deg odd)).sum = ∑ s, par odd (i s) ∧ (∀ u ∈ L, ∀ j ∈ u, ∃ s, j = i s) ∧
        cycleProduct odd π (fun s => [i s]) = (-1 : ℂ) ^ n • wordProduct odd L ∧ ∀ u ∈ L, u.countP S ≤ 1 := by
  obtain ⟨L, n, m, h1, h2, h3, h4, h5, h6, h7⟩ := cycleProduct_closed_map odd q π (fun s => [i s])
    (fun s => q.src (i s)) fun s => ⟨List.cons_ne_nil _ _, rfl, h s⟩
  refine ⟨L, n, h1, h2, by simpa using h3, by simpa using h4, h5, fun u hu => ?_⟩
  obtain ⟨t, rfl⟩ := List.get_of_mem hu
  rw [h7 S t]
  by_contra h8
  -- otherwise two letters in `S` are in the same cycle
  have h9 (s) : (if m s = t then ([i s] : List I).countP S else 0) = if m s = t ∧ S (i s) then 1 else 0 := by
    by_cases h10 : m s = t <;> by_cases h11 : S (i s) <;> simp [h10, h11]
  rw [Finset.sum_congr rfl fun s _ => h9 s, ← Finset.card_filter, not_le, Finset.one_lt_card] at h8
  obtain ⟨a, ha, b, hb, hab⟩ := h8
  obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
  exact hab (hS a b ha2 hb2 (h6 a b (ha1.trans hb1.symm)))

end HTProof.Strings
end

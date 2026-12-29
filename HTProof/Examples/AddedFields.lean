module

public import HTProof.Examples.OneLoop
public import HTProof.Fields.Solutions.MappedBrackets

/-!
# Theories with more fields

Layer D, for statements D6 and D21 of `SPEC.md`. A density defines a theory if it gives a zero of
eta over every parameter algebra (`PairingData.Consistent`).

* `LetterMap.consistent`: let a map of the letters of a theory to those of another theory preserve
  the pairings. Then the image of a density which defines a theory defines a theory. An example is
  the inclusion of the fields in a theory with more fields.
* `PairingData.Consistent.add_higher`: let the fields be of two types, such that only fields of
  different types are paired, for example fields and momenta, and let every word have at most one
  momentum. Let `F` define a theory, and add terms `F'` with new fields. If the density `F + F'`
  solves the classical master equation, and if in every word of `F'` the momentum is a new one and
  is higher than all other letters, then `F + F'` defines a theory. The heights are numbers, the
  same for the two fields of a pair, and zero for the fields in `F`.

If there is a topological direction, only the classical master equation is needed for the second
statement. Otherwise there are terms with one loop, in which every word has a paired momentum. By
the heights the words of `F'` do not occur in them (`PairingData.loop_height`,
`PairingData.loopTotal_height`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Koszul TensorProduct Operator.PairingData
open scoped Classical

/-! ### Words which do not occur in a loop -/

/-- Let each pair join a letter of type `b` to a letter of the same height which is not of type `b`.
Let each vertex have at most one letter of type `b`, and let this letter be higher than the letters
of the vertex which are not of type `b` and not of height zero. If there are as many pairs as
vertices, all paired letters have height zero. For otherwise the partner of the highest paired
letter of type `b` is at a vertex with a paired letter of type `b` which is even higher. -/
theorem pairs_height_zero {l n : ℕ} {w : Fin l → Fin n} (p : Matching w) (b : Fin l → Prop)
    (ht : Fin l → ℕ) (hn : p.val.card = n)
    (hb : ∀ e ∈ p.val, ∃ i ∈ ends e, ∃ j ∈ ends e, b i ∧ ¬b j ∧ ht i = ht j)
    (hw : ∀ i j, w i = w j → b i → b j → i = j)
    (hh : ∀ i j, w i = w j → b i → ¬b j → ht j ≠ 0 → ht j < ht i) :
    ∀ e ∈ p.val, ∃ i ∈ ends e, b i ∧ ht i = 0 := by
  rcases p.val.eq_empty_or_nonempty with h | hp
  · simp [h]
  have : Nonempty (Fin l) := ⟨(ofLex hp.choose).1⟩
  choose! s hs t _ hst using hb
  obtain ⟨e, he, hm⟩ := Finset.exists_max_image p.val (fun e => ht (s e)) hp
  have h0 : ht (s e) = 0 := by
    by_contra h0
    have h := card_pairs_le p b (Finset.univ.erase (w (t e))) (fun f hf =>
      ⟨s f, hs f hf, (hst f hf).1, Finset.mem_erase.mpr ⟨fun hft => ?_, Finset.mem_univ _⟩⟩) hw
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
      have := (w (t e)).pos
      omega
    · have h3 := (hst e he).2.2
      have h1 := hh _ _ hft (hst f hf).1 (hst e he).2.1 (h3 ▸ h0)
      have h2 := hm f hf
      omega
  exact fun f hf => ⟨s f, hs f hf, (hst f hf).1, Nat.le_zero.mp (h0 ▸ hm f hf)⟩

namespace Operator.PairingData

open JetWord
open Examples.ChiralDefect (loopTotal)
open Examples.HolomorphicGauge (parameter_ne_zero zero_of_tmul)

variable {ν : Type} {H T : ℕ}

section Height

variable (G : PairingData ν H T) {β : ν → Prop} {l : ν → ℕ}
  (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j)) (hl : ∀ i j, G.pair i j ≠ 0 → l i = l j)

include hβ hl

/-- Let every nonzero pairing be between a letter of type `β` and a letter of the same height which
is not of type `β`. Let every word have at most one letter of type `β`, and let this letter be
higher than the letters which are not of type `β` and not of height zero. If a contributing matching
has as many pairs as there are words, every word has a letter of type `β` and height zero. -/
theorem loop_height {B : Type} {X : B → JetWord ν H}
    (hX : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → β ((X i).label a') → a = a')
    (hh : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → ¬β ((X i).label a') →
      l ((X i).label a') ≠ 0 → l ((X i).label a') < l ((X i).label a))
    {n : ℕ} (u : Fin (n + 1) → B) (p : Matching (JetWord.owner (X ∘ u)))
    (hp : p.val.card = n + 1)
    (h : G.output (labels (X ∘ u)) 1 p (tensorJets (jets (X ∘ u))) ≠ 0) (v : Fin (n + 1)) :
    ∃ a, β ((X (u v)).label a) ∧ l ((X (u v)).label a) = 0 := by
  have h1 := pairs_height_zero p (β ∘ labels (X ∘ u)) (l ∘ labels (X ∘ u)) hp (fun f hf => by
      obtain ⟨i, hi, j, hj, hbi, hbj, h⟩ := G.output_ends _ _ p _ β hβ h f hf
      exact ⟨i, hi, j, hj, hbi, hbj, h.elim (hl _ _) fun h => (hl _ _ h).symm⟩)
    (charge_unique X β hX u) fun i j h hi hj h0 => by
      obtain ⟨v, i, j, rfl, rfl⟩ := same_owner (X ∘ u) h
      simp only [Function.comp_apply, labels_place] at hi hj h0 ⊢
      exact hh (u v) i j hi hj h0
  let M (v : Fin (n + 1)) : Prop := ∃ a, β ((X (u v)).label a) ∧ l ((X (u v)).label a) = 0
  have h2 := card_pairs_le p (β ∘ labels (X ∘ u)) (Finset.univ.filter M) (fun f hf => by
    obtain ⟨i, hi, hb, h0⟩ := h1 f hf
    refine ⟨i, hi, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨v, i, j, rfl, hj⟩ := same_owner (X ∘ u) (rfl : JetWord.owner (X ∘ u) i = _)
    simp only [Function.comp_apply, labels_place] at hb h0
    rw [owner_place]
    exact ⟨i, hb, h0⟩) (charge_unique X β hX u)
  refine (Finset.card_filter_eq_iff (s := Finset.univ) (p := M)).mp
    (le_antisymm (Finset.card_filter_le _ _) ?_) v (Finset.mem_univ v)
  rw [Finset.card_univ, Fintype.card_fin]
  exact hp.ge.trans h2

/-- **The terms with one loop** do not change if words `Y` are added in which the letter of type `β`
is not of height zero and higher than the other letters. The words `X` contain only letters of
height zero. -/
theorem loopTotal_height {B J : Type} [Fintype B] [Fintype J] {X : B → JetWord ν H}
    {Y : J → JetWord ν H}
    (hX : ∀ i (a a' : Fin (X i).len), β ((X i).label a) → β ((X i).label a') → a = a')
    (hX' : ∀ i a, l ((X i).label a) = 0)
    (hY : ∀ i (a a' : Fin (Y i).len), β ((Y i).label a) → β ((Y i).label a') → a = a')
    (hY' : ∀ i a, β ((Y i).label a) → l ((Y i).label a) ≠ 0 ∧ ∀ a', ¬β ((Y i).label a') →
      l ((Y i).label a') < l ((Y i).label a)) (x : B → ℂ) (y : J → ℂ) :
    loopTotal (Sum.elim X Y) (Sum.elim x y) G = loopTotal X x G := by
  refine (Fintype.sum_of_injective (fun u : Fin (H + 1) → B => Sum.inl ∘ u)
    Sum.inl_injective.comp_left _ _ (fun u hu => ?_) fun u => rfl).symm
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => by_contra fun h0 => hu ?_)
  have h1 := G.loop_height hβ hl (X := Sum.elim X Y) (Sum.forall.mpr ⟨hX, hY⟩)
    (Sum.forall.mpr ⟨fun i a a' _ _ h => absurd (hX' i a') h,
      fun i a a' h h' _ => (hY' i a h).2 a' h'⟩) u p (Finset.mem_filter.mp hp).2
        fun h => h0 (by rw [h, map_zero])
  have h2 (v : Fin (H + 1)) : ∃ i, .inl i = u v := by
    obtain ⟨a, ha, ha'⟩ := h1 v
    generalize u v = i at a ha ha'
    rcases i with i | i
    · exact ⟨i, rfl⟩
    · exact absurd ha' (hY' i a ha).1
  choose w hw using h2
  exact ⟨w, funext hw⟩

end Height

/-- **Adding fields in triangular form.** Let every nonzero pairing be between a letter of type `β`
and a letter of the same height which is not of type `β`. Let `F` define a theory, and let its words
have at most one letter of type `β` and only letters of height zero. Let the words of `F'` have at
most one letter of type `β`, and let this letter be of positive height and higher than the letters
which are not of type `β`. If `F + F'` solves the classical master equation, it defines a theory. In
the terms with one loop the words of `F'` do not occur. -/
theorem Consistent.add_higher [Fintype ν] {G : PairingData ν H T} {F F' : Alg G.odd H}
    (h : G.Consistent F) (hF : Homogeneous G.odd (H + T) F') {β : ν → Prop} {l : ν → ℕ}
    (hβ : ∀ i j, G.pair i j ≠ 0 → (β i ↔ ¬β j)) (hl : ∀ i j, G.pair i j ≠ 0 → l i = l j)
    (hw : F ∈ wordSpan G.odd fun n a =>
      (∀ i j : Fin n, β (a i) → β (a j) → i = j) ∧ ∀ i, l (a i) = 0)
    (hw' : F' ∈ wordSpan G.odd fun n a => (∀ i j : Fin n, β (a i) → β (a j) → i = j) ∧
      ∀ i, β (a i) → l (a i) ≠ 0 ∧ ∀ j, ¬β (a j) → l (a j) < l (a i))
    (hc : G.selfBracket (F + F') = 0) : G.Consistent (F + F') := by
  have hs := h.homogeneous.add hF
  refine ⟨h.pos, h.compatible, hs, fun R _ _ P r hr he => ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · obtain ⟨w, hv⟩ := exists_words _ hw h.homogeneous
    obtain ⟨w', hv'⟩ := exists_words _ hw' hF
    let x (i : {i : w.index // 0 < w.len i}) : ℂ := w.coeff i.val
    let y (i : {i : w'.index // 0 < w'.len i}) : ℂ := w'.coeff i.val
    -- the terms with one loop cancel for `F`
    have h1 : loopTotal w.input x G = 0 := by
      have hr := Parameters.coupling_mem (H + 3)
      have h2 := (Examples.ChiralDefect.eta_loop x G hβ (fun i => (w.good i.val).1) h.pos
        h.compatible (Parameters.truncated (H + 3)) h.homogeneous hr rfl
          (fun i _ => G.degree_input w i) ((G.present_input w _).trans (by rw [hv]))).symm.trans
            (congrArg Subtype.val (h.eta _ hr rfl))
      have h3 := (congrArg (· + _) (congrArg Subtype.val (h.eta_loop _ hr rfl 0))).symm.trans h2
      exact zero_of_tmul (parameter_ne_zero H) ((smul_eq_zero.mp ((zero_add _).symm.trans h3))
        |>.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
    have h2 : loopTotal (Sum.elim w.input w'.input) (Sum.elim x y) G = 0 :=
      (G.loopTotal_height hβ hl (fun i => (w.good i.val).1) (fun i => (w.good i.val).2)
        (fun i => (w'.good i.val).1) (fun i => (w'.good i.val).2) x y).trans h1
    refine Subtype.ext ((Examples.ChiralDefect.eta_loop (X := Sum.elim w.input w'.input)
      (Sum.elim x y) G hβ (Sum.forall.mpr ⟨fun i => (w.good i.val).1, fun i => (w'.good i.val).1⟩)
        h.pos h.compatible P hs hr he (Sum.forall.mpr ⟨fun i _ => G.degree_input w i,
          fun i _ => G.degree_input w' i⟩) ?_).trans ?_)
    · rw [map_add, add_tmul, ← hv, ← hv', ← G.present_input, ← G.present_input]
      exact Fintype.sum_sum_type _
    · rw [h2, zero_tmul, smul_zero, add_zero, G.eta_classical_limit h.pos h.compatible _
        (zero_smul _ _), hc, zero_tmul, smul_zero]
      rfl
  · exact G.eta_zero_of_classical h.pos h.compatible P (C := fun n a => ∀ i j : Fin n,
      β (a i) → β (a j) → i = j) (fun _ X hX => G.treeLevel_of_charge X hT β hβ hX) hs
        (add_mem (wordSpan_mono _ (fun _ _ h => h.1) hw) (wordSpan_mono _ (fun _ _ h => h.1) hw'))
          hc hr he

end Operator.PairingData

/-! ### Theories with more fields -/

/-- **The image of a density which defines a theory** under a map of the letters which preserves the
pairings defines a theory. -/
theorem LetterMap.consistent {ν μ : Type} {H T : ℕ} {F : PairingData ν H T}
    {F' : PairingData μ H T} {L : LetterMap F.odd F'.odd} (hL : L.Preserves F F')
    (hF' : F'.fields.Compatible) {x : Alg F.odd H} (h : F.Consistent x) :
    F'.Consistent (L.alg x) := by
  have hx := L.alg_homogeneous h.homogeneous
  refine ⟨h.pos, hF', hx, fun R _ _ P => ?_⟩
  suffices h1 : ∀ (r : R) (hr : r ∈ (P.withLoop 1).ideal) (he : (P.withLoop 1).parity r = r),
      F'.eta h.pos hF' (P.withLoop 1) (F'.coupling _ hx hr he) = 0 by rwa [P.withLoop_one] at h1
  intro r hr he
  have h1 : L.space (F.coupling P h.homogeneous hr he) = F'.coupling P hx hr he :=
    Subtype.ext (congrArg (· ⊗ₜ[ℂ] r) (L.onIn_class x))
  refine Subtype.ext ((congrArg (fun g : F'.SpaceAt P (H + T) =>
    (F'.eta h.pos hF' (P.withLoop 1) g).val) h1).symm.trans
      ((eta_space hL h.pos h.compatible hF' 1 _).trans ?_))
  exact (congrArg (fun g => (L.onIn (F := F) (F' := F')).rTensor R g.val)
    (h.eta_loop P hr he 1)).trans (map_zero _)

end HTProof.Pairing
end

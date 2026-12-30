module

public import HTProof.Strings.ActiveStops
public import HTProof.Strings.StopWords
public import HTProof.Uniform.DefectSpectators
public import HTProof.Uniform.MesonMatching

/-!
# Spectators with mesons

Layer F, statement M4 (b) of `SPEC.md`, section 8, for the mesons of M9, in the bulk and with a defect. Let `f` be the
type of which there is exactly one index. Products `y v` of closed words are placed at the vertices `v` of a graph,
which is given by a matching `p` of the letters. The two letters of every pair have opposite types, as for all pairs
with `η^{ij} ≠ 0`. The words of `(y v).cut f` are the mesons at `v` and the words without the type `f` (`cutAll`). In
`SPEC.md` the mesons at every vertex are written as one closed word, in any order. This is a special case, and then
`k_p = mesonOrder` is the power of `ħ` for the matching in the sum over the graphs. At a vertex `v` let `n` be the
number of the words without the type `f` with letters in pairs (`activeColours`), and let `m` be the number of the
mesons with letters in pairs (`activeMesons`).

* `meson_spectators`: if the graph is a Laman graph, then `2 n + m ≤ k_p + 1` for `m ≥ 1`, and `2 n ≤ k_p + 2` for
  `m = 0`. So every further word costs `ħ²`, and every further meson costs `ħ`.
* `meson_spectators_order_zero`: in the order zero in `ħ` at most one word or one meson of each vertex has letters in
  pairs.
* `meson_spectators_defect`, `meson_spectators_single`: the same bound for a connected tight graph with a defect, for
  the vertices on the defect, and for all vertices if exactly one is on the defect.
* `meson_spectators_defectTerm`: let there be at least two topological directions normal to the defect. Then the bound
  holds at all vertices for every matching with vertices of both kinds which contributes to the vector field on the
  defect. For the graphs with all vertices on the defect it is `meson_spectators` for the theory on the defect.

The bound holds for every vertex which does not disconnect the graph (`meson_active_le`). For the proof the mesons at
each other vertex are joined to one closed word (`joinOthers`), and the mesons at `v` are words of their own.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels place owner_place labels_place place_surj labelsOfWords_place)
open scoped Classical

/-! ## Words with letters in pairs -/

section Matching

variable {n l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (S : Fin l → Prop) (σ : Perm (Fin l))

/-- **The number of the words without stops at the vertex `v` with letters in pairs.** For mesons the stops are the
letters with rows of the type `f`. -/
def activeColours (v : Fin (n + 1)) : ℕ := Nat.card {z : Quot fun i j => j = σ i //
  (∀ i, Quot.mk _ i = z → ¬S i) ∧ ∃ i, Quot.mk _ i = z ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e}

/-- **The number of the words with stops at the vertex `v` with letters in pairs.** For a product of mesons and closed
words these words are the mesons. -/
def activeMesons (v : Fin (n + 1)) : ℕ := Nat.card {z : Quot fun i j => j = σ i //
  (¬∀ i, Quot.mk _ i = z → ¬S i) ∧ ∃ i, Quot.mk _ i = z ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e}

variable {p S σ} {σ' : Perm (Fin l)}

theorem activeColours_same (h : SameUpToStops S σ σ') (v : Fin (n + 1)) :
    activeColours p S σ' v = activeColours p S σ v := by
  have key {σ σ' : Perm (Fin l)} (h : SameUpToStops S σ σ') : activeColours p S σ v ≤ activeColours p S σ' v := by
    have h1 (z : {z : Quot fun i j => j = σ i // (∀ i, Quot.mk _ i = z → ¬S i) ∧
        ∃ i, Quot.mk _ i = z ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e}) (y : Fin l) :
          (Quot.mk _ y : Quot fun i j => j = σ' i) = Quot.mk _ z.2.2.choose ↔
            (Quot.mk _ y : Quot fun i j => j = σ i) = z.1 := by
      have h2 := z.2.2.choose_spec.1
      refine (h.mk_iff (fun y hy => z.2.1 y (hy.trans h2)) y).trans ?_
      rw [h2]
    refine Nat.card_le_card_of_injective (fun z => ⟨Quot.mk _ z.2.2.choose,
      fun y hy => z.2.1 y ((h1 z y).mp hy), z.2.2.choose, rfl, z.2.2.choose_spec.2⟩) fun z z' hz => ?_
    refine Subtype.ext ?_
    rw [← z.2.2.choose_spec.1]
    exact (h1 z' _).mp (congrArg Subtype.val hz)
  exact le_antisymm (key h.symm) (key h)

/-- Letters of one word at the vertex `v` are also in one word for a permutation which has the same words at `v`. -/
theorem mk_eq_of_congr (hσ : ∀ i, w (σ i) = w i) {v : Fin (n + 1)} (h : ∀ i, w i = v → σ' i = σ i) {i j : Fin l}
    (hi : w i = v) (hij : (Quot.mk _ j : Quot fun i j => j = σ i) = Quot.mk _ i) :
    (Quot.mk _ j : Quot fun i j => j = σ' i) = Quot.mk _ i := by
  let F : Fin l → Prop := fun t => w t = v → (Quot.mk _ t : Quot fun i j => j = σ' i) = Quot.mk _ i
  have h1 (t : Fin l) : F (σ t) = F t := by
    by_cases ht : w t = v
    · refine propext ⟨fun h2 _ => ?_, fun h2 _ => ?_⟩
      · rw [← h2 ((hσ t).trans ht), ← h t ht, mk_next]
      · rw [← h2 ht, ← h t ht, mk_next]
    · exact propext ⟨fun _ h2 => absurd h2 ht, fun _ h2 => absurd ((hσ t).symm.trans h2) ht⟩
  have hj : w j = w i := congrArg (Quot.lift w fun a b hab => by rw [hab, hσ]) hij
  exact (congrArg (Quot.lift F fun a b hab => by rw [hab, h1]) hij).mpr (fun _ => rfl) (hj.trans hi)

/-- The number of the words with stops at `v` depends only on the words at `v`. -/
theorem activeMesons_congr (hσ : ∀ i, w (σ i) = w i) (hσ' : ∀ i, w (σ' i) = w i) {v : Fin (n + 1)}
    (h : ∀ i, w i = v → σ' i = σ i) : activeMesons p S σ' v = activeMesons p S σ v := by
  have key {σ σ' : Perm (Fin l)} (hσ : ∀ i, w (σ i) = w i) (hσ' : ∀ i, w (σ' i) = w i)
      (h : ∀ i, w i = v → σ' i = σ i) : activeMesons p S σ v ≤ activeMesons p S σ' v := by
    refine Nat.card_le_card_of_injective (fun z => ⟨Quot.mk _ z.2.2.choose, fun h1 => z.2.1 fun i hi => ?_,
      z.2.2.choose, rfl, z.2.2.choose_spec.2⟩) fun z z' hz => Subtype.ext ?_
    · exact h1 i (mk_eq_of_congr hσ h z.2.2.choose_spec.2.1 (hi.trans z.2.2.choose_spec.1.symm))
    · rw [← z.2.2.choose_spec.1, ← z'.2.2.choose_spec.1]
      exact mk_eq_of_congr hσ' (fun i hi => (h i hi).symm) z'.2.2.choose_spec.2.1 (congrArg Subtype.val hz)
  exact le_antisymm (key hσ' hσ fun i hi => (h i hi).symm) (key hσ hσ' h)

/-- The words without stops with letters in pairs are among all words with letters in pairs. -/
theorem activeColours_le (v : Fin (n + 1)) : activeColours p S σ v ≤ activeWords p σ v :=
  Nat.card_le_card_of_injective (fun z => ⟨z.1, z.2.2⟩) fun z z' h => Subtype.ext (by
    have h1 := congrArg Subtype.val h
    exact h1)

end Matching

/-! ## Tuples of products of mesons and closed words -/

section Tuple

variable {ι A : Type} {q : Types ι A} {f : A} {K n : ℕ}

variable (f) in
/-- **The mesons at each vertex**, and the words without the type `f`. The letters are the same. -/
abbrev cutAll (y : Fin (n + 1) → TraceWord q K) (v : Fin (n + 1)) : TraceWord q K := (y v).cut f

variable (x : Fin (n + 1) → TraceWord q K)

variable (f) in
/-- The next letters at the vertex `u`, if the mesons at each vertex other than `v` are joined to one closed word. -/
def othersNext (v u : Fin (n + 1)) : Perm (Fin (x u).len) :=
  if u = v then (x u).next else (exists_join (rowsOf q f (x u).label) (x u).next).choose

theorem othersNext_self (v : Fin (n + 1)) : othersNext f x v v = (x v).next := ite_eq_left rfl

theorem othersNext_ne {v u : Fin (n + 1)} (h : u ≠ v) : othersNext f x v u = ((x u).join f).next := ite_eq_right h

theorem othersNext_same (v u : Fin (n + 1)) :
    SameUpToStops (rowsOf q f (x u).label) (x u).next (othersNext f x v u) := by
  by_cases h : u = v
  · rw [h, othersNext_self]
    exact .refl _ _
  · rw [othersNext_ne x h]
    exact (exists_join _ _).choose_spec.1

variable (f) in
/-- **The mesons at each vertex other than `v` joined to one closed word.** The words at `v` are not changed. -/
def joinOthers (v u : Fin (n + 1)) : TraceWord q K :=
  (x u).withNext (f := f) (othersNext f x v u) (othersNext_same x v u)

/-- The next letters after the words are cut into mesons are the same up to the letters with rows of the type `f`. -/
theorem nextAll_cut (y : Fin (n + 1) → TraceWord q K) :
    SameUpToStops (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) (nextAll y) := .symm fun s => by
  refine place_cases y (P := fun s => ¬rowsOf q f (labels (lists y)) (nextAll y s) →
    nextAll (cutAll f y) s = nextAll y s) (fun v j hj => ?_) s
  rw [nextAll_place, rowsOf, labels_place] at hj
  refine (nextAll_place (cutAll f y) v j).trans (Eq.trans ?_ (nextAll_place y v j).symm)
  exact congrArg (place (lists y) v) (same_cut j hj)

theorem nextAll_joinOthers (v : Fin (n + 1)) :
    SameUpToStops (rowsOf q f (labels (lists x))) (nextAll x) (nextAll (joinOthers f x v)) := fun s => by
  refine place_cases x (P := fun s => ¬rowsOf q f (labels (lists x)) (nextAll x s) →
    nextAll (joinOthers f x v) s = nextAll x s) (fun u j hj => ?_) s
  rw [nextAll_place, rowsOf, labels_place] at hj
  refine (nextAll_place (joinOthers f x v) u j).trans (Eq.trans ?_ (nextAll_place x u j).symm)
  exact congrArg (place (lists x) u) (othersNext_same x v u j hj)

/-- The words at `v` are not changed. -/
theorem nextAll_joinOthers_self {v : Fin (n + 1)} {s : Fin (JetWord.size (lists x))} (hs : owner (lists x) s = v) :
    nextAll (joinOthers f x v) s = nextAll x s := by
  obtain ⟨j, rfl⟩ := place_surj (lists x) hs
  refine (nextAll_place (joinOthers f x v) v j).trans (Eq.trans ?_ (nextAll_place x v j).symm)
  exact congrArg (place (lists x) v) (DFunLike.congr_fun (othersNext_self x v) j)

/-- At the other vertices all letters with rows of the type `f` are in one word. -/
theorem nextAll_joinOthers_joined {v : Fin (n + 1)} (s s' : Fin (JetWord.size (lists x)))
    (hs : rowsOf q f (labels (lists x)) s) (hs' : rowsOf q f (labels (lists x)) s')
    (h : owner (lists x) s = owner (lists x) s') (hv : owner (lists x) s ≠ v) :
    (Quot.mk _ s : Quot fun i j => j = nextAll (joinOthers f x v) i) = Quot.mk _ s' := by
  obtain ⟨j, hj⟩ := place_surj (lists x) (rfl : owner (lists x) s = owner (lists x) s)
  obtain ⟨j', hj'⟩ := place_surj (lists x) h.symm
  rw [← hj, rowsOf, labels_place] at hs
  rw [← hj', rowsOf, labels_place] at hs'
  rw [← hj, ← hj']
  have h1 := (x (owner (lists x) s)).join_joined (f := f) j j' hs hs'
  refine congrArg (Quot.map (rb := fun i j => j = nextAll (joinOthers f x v) i) (place (lists x) (owner (lists x) s))
    fun a b hab => ?_) h1
  rw [hab, ← othersNext_ne x hv]
  exact (nextAll_place (joinOthers f x v) _ a).symm

/-- Letters at one vertex which are in one word of the tuple are in one word at this vertex. -/
theorem mk_place {v : Fin (n + 1)} {i j : Fin (x v).len}
    (h : (Quot.mk _ (place (lists x) v i) : Quot fun a b => b = nextAll x a) = Quot.mk _ (place (lists x) v j)) :
    (Quot.mk _ i : Quot fun a b => b = (x v).next a) = Quot.mk _ j := by
  let F := JetWord.labelsOfWords (β := Σ u, Quot fun a b => b = (x u).next a) (lists x) fun u i => ⟨u, Quot.mk _ i⟩
  have h1 : ∀ s, F (nextAll x s) = F s := place_cases x (P := fun s => F (nextAll x s) = F s) fun u i => by
    rw [nextAll_place]
    simp only [F, labelsOfWords_place]
    exact congrArg (Sigma.mk u) (mk_next _ i)
  have h2 : F (place (lists x) v i) = F (place (lists x) v j) :=
    congrArg (Quot.lift F fun a b hab => by rw [hab, h1]) h
  simp only [F, labelsOfWords_place] at h2
  exact eq_of_heq (Sigma.mk.inj h2).2

/-! ## The bound -/

variable {x} {p : Matching (owner (lists x))} {v : Fin (n + 1)} {σ : Perm (Fin (JetWord.size (lists x)))}

/-- **The bound for a vertex which does not disconnect the graph.** Let `x` be a product of mesons and closed words at
the vertex `v`, and let the letters of every pair have opposite types (`ho`). Let `σ` be a permutation of the letters at
each vertex (`hσ`) which is the same as that of `x` up to the letters with rows of the type `f` (`hs`), for example if
the mesons are joined to one closed word. Let `k_p` be the power of `ħ` for the matching and `σ`. If `n` words without
the type `f` and `m` mesons at `v` have letters in pairs, then `2 n + m ≤ k_p + 1` for `m ≥ 1`, and `2 n ≤ k_p + 2` for
`m = 0`. -/
theorem meson_active_le (hx : (x v).Mesonic f) (hσ : ∀ i, owner (lists x) (σ i) = owner (lists x) i)
    (hs : SameUpToStops (rowsOf q f (labels (lists x))) (nextAll x) σ)
    (ho : ∀ e ∈ p.val, q.src (labels (lists x) (ofLex e).1) = q.tgt (labels (lists x) (ofLex e).2) ∧
      q.tgt (labels (lists x) (ofLex e).1) = q.src (labels (lists x) (ofLex e).2)) (hg : (graph p).Connected)
    (hv : ∀ F : Fin (n + 1) → Prop, (∀ e, (graph p).src e ≠ v → (graph p).tgt e ≠ v →
      F ((graph p).src e) = F ((graph p).tgt e)) → ∀ a b, a ≠ v → b ≠ v → F a = F b) :
    2 * activeColours p (rowsOf q f (labels (lists x))) (nextAll x) v +
        activeMesons p (rowsOf q f (labels (lists x))) (nextAll x) v +
          min (activeMesons p (rowsOf q f (labels (lists x))) (nextAll x) v) 1 ≤
      mesonOrder q f p σ (labels (lists x)) + 2 := by
  let S := rowsOf q f (labels (lists x))
  let σ' : Perm (Fin (JetWord.size (lists x))) := nextAll (joinOthers f x v)
  have hσ' : ∀ i, owner (lists x) (σ' i) = owner (lists x) i := owner_nextAll (joinOthers f x v)
  have h1 : activeColours p S σ v = activeColours p S (nextAll x) v := activeColours_same hs v
  have h2 : activeColours p S σ' v = activeColours p S (nextAll x) v := activeColours_same (nextAll_joinOthers x v) v
  have h3 : activeMesons p S σ' v = activeMesons p S (nextAll x) v :=
    activeMesons_congr (owner_nextAll x) hσ' fun i hi => nextAll_joinOthers_self x hi
  have h4 : 2 * genus p σ ≤ mesonOrder q f p σ (labels (lists x)) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  change 2 * activeColours p S (nextAll x) v + activeMesons p S (nextAll x) v +
    min (activeMesons p S (nextAll x) v) 1 ≤ mesonOrder q f p σ (labels (lists x)) + 2
  rcases Nat.eq_zero_or_pos (activeMesons p S (nextAll x) v) with hm | hm
  · have h5 := (activeColours_le (p := p) (S := S) (σ := σ) v).trans (activeWords_le_of_not_cut hσ v hv)
    omega
  · have h5 : Lines.Constant (Surface.boundary (places p) σ) (Surface.rest (places p)) S := fun s h =>
      congrArg (· = f) (constant_types (closed_same (closed_nextAll x) hs) ho s h)
    have h6 := withStop_le_lines (Surface.boundary (places p) σ) (Surface.rest_injective (places p)) h5
    have h7 := Surface.card_active_stops_le (places p) (S := S) (σ := σ) (σ' := σ') (owner (lists x)) hσ hσ'
      (owner_surjective x) (joined_connected hg) (hs.symm.trans (nextAll_joinOthers x v))
      (Surface.letter_cases (places p) (P := fun i => Surface.partner (places p) i ≠ i →
        owner (lists x) (Surface.partner (places p) i) ≠ owner (lists x) i)
          (fun a _ => by rw [Surface.partner_start]; exact ((graph p).src_ne_tgt a).symm)
          (fun a _ => by rw [Surface.partner_finish]; exact (graph p).src_ne_tgt a)
          (fun k h => absurd (Surface.partner_rest _ k) h)) v
      (fun F hF => hv F fun a h1 h2 => by
        have h3 := hF (Surface.start (places p) a) h1
        rw [Surface.partner_start] at h3
        exact h3 h2)
      (fun s s' hs hs' h hv => nextAll_joinOthers_joined x s s' hs hs' h hv)
      (fun s s' hs hs' hsv h => ?_) (by
        simp only [partner_ne_iff]
        exact hm.trans_eq h3.symm)
    · simp only [partner_ne_iff, Nat.card_fin] at h7
      change 2 * activeColours p S σ' v + activeMesons p S σ' v ≤ 2 * genus p σ + _ at h7
      rw [Nat.card_eq_fintype_card] at h6
      have h8 : mesonOrder q f p σ (labels (lists x)) = 2 * genus p σ +
          Fintype.card {c : ClosedLine p σ // S c.1.out} + (withStop (S ∘ freeLabel p) (newWords p σ) - 1) := rfl
      have h9 : withStop S (Surface.boundary (places p) σ) ≤ withStop (S ∘ freeLabel p) (newWords p σ) +
          Fintype.card {c : ClosedLine p σ // S c.1.out} := h6
      omega
    · -- two mesons at `v` are different words
      have hs'v : owner (lists x) s' = v := by
        have h9 : owner (lists x) s = owner (lists x) s' :=
          congrArg (Quot.lift (owner (lists x)) fun a b hab => by rw [hab]; exact (hσ' a).symm) h
        exact h9.symm.trans hsv
      have h9 : (Quot.mk _ s : Quot fun i j => j = nextAll x i) = Quot.mk _ s' :=
        mk_eq_of_congr hσ' (fun i hi => (nextAll_joinOthers_self x hi).symm) hs'v h
      obtain ⟨j, rfl⟩ := place_surj (lists x) hsv
      obtain ⟨j', rfl⟩ := place_surj (lists x) hs'v
      have h10 (j : Fin (x v).len) (hj : S (place (lists x) v j)) : rowsOf q f (x v).label j := by
        change q.src (labels (lists x) (place (lists x) v j)) = f at hj
        rwa [labels_place] at hj
      rw [hx j j' (h10 j hs) (h10 j' hs') (mk_place x h9)]

variable {y : Fin (n + 1) → TraceWord q K} {p : Matching (owner (lists y))}

/-- **M4 (b) with mesons.** Let the graph of the matching be a Laman graph, and let the two letters of every pair have
opposite types (`ho`). If `n` words without the type `f` and `m` mesons at a vertex have letters in pairs, then
`2 n + m ≤ k_p + 1` for `m ≥ 1`, and `2 n ≤ k_p + 2` for `m = 0`. Here `k_p` is the power of `ħ` for the matching. -/
theorem meson_spectators {H T : ℕ} (hd : 0 < H + T)
    (ho : ∀ e ∈ p.val, q.src (labels (lists y) (ofLex e).1) = q.tgt (labels (lists y) (ofLex e).2) ∧
      q.tgt (labels (lists y) (ofLex e).1) = q.src (labels (lists y) (ofLex e).2)) (hl : (graph p).Laman H T)
    (v : Fin (n + 1)) :
    2 * activeColours p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
        activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
          min (activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v) 1 ≤
      mesonOrder q f p (nextAll y) (labels (lists y)) + 2 := by
  rcases Nat.eq_zero_or_pos p.val.card with h1 | h1
  · -- there are no pairs
    have h2 (i) (h : ∃ e ∈ p.val, i ∈ ends e) : False := by
      obtain ⟨e, he, -⟩ := h
      rw [Finset.card_eq_zero.mp h1] at he
      exact Finset.notMem_empty _ he
    have h3 : activeColours p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v = 0 :=
      Nat.card_eq_zero.mpr (.inl ⟨fun z => h2 _ z.2.2.choose_spec.2.2⟩)
    have h4 : activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v = 0 :=
      Nat.card_eq_zero.mpr (.inl ⟨fun z => h2 _ z.2.2.choose_spec.2.2⟩)
    omega
  · exact meson_active_le (x := cutAll f y) (y v).cut_mesonic (owner_nextAll y) (nextAll_cut y) ho
      (hl.connected hd h1) fun F hF _ _ ha hb => hl.eq_of_adj v F hF ha hb

/-- **The order zero in `ħ`.** Let the matching be as in `meson_spectators`. If its power `k_p` of `ħ` is zero, at most
one word without the type `f` or one meson at each vertex has letters in pairs. -/
theorem meson_spectators_order_zero {H T : ℕ} (hd : 0 < H + T)
    (ho : ∀ e ∈ p.val, q.src (labels (lists y) (ofLex e).1) = q.tgt (labels (lists y) (ofLex e).2) ∧
      q.tgt (labels (lists y) (ofLex e).1) = q.src (labels (lists y) (ofLex e).2)) (hl : (graph p).Laman H T)
    (h0 : mesonOrder q f p (nextAll y) (labels (lists y)) = 0) (v : Fin (n + 1)) :
    activeColours p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
      activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v ≤ 1 := by
  have h1 := meson_spectators (f := f) hd ho hl v
  omega

variable {h t r s : ℕ} {D : Finset (Fin (n + 1))} {E : Finset (Fin p.val.card)}

/-- **M4 (b) with a defect and mesons.** Let the graph of the matching be connected and tight, and let the two letters
of every pair have opposite types. The bound holds for the vertices on the defect. -/
theorem meson_spectators_defect
    (ho : ∀ e ∈ p.val, q.src (labels (lists y) (ofLex e).1) = q.tgt (labels (lists y) (ofLex e).2) ∧
      q.tgt (labels (lists y) (ofLex e).1) = q.src (labels (lists y) (ofLex e).2)) (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) E h t r s) {v : Fin (n + 1)} (hv : v ∈ D) :
    2 * activeColours p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
        activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
          min (activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v) 1 ≤
      mesonOrder q f p (nextAll y) (labels (lists y)) + 2 :=
  meson_active_le (x := cutAll f y) (y v).cut_mesonic (owner_nextAll y) (nextAll_cut y) ho hg
    fun F hF _ _ ha hb => hl.eq_of_adj hg hv F hF ha hb

/-- For such a matching the bound holds for every vertex if exactly one vertex is on the defect. -/
theorem meson_spectators_single
    (ho : ∀ e ∈ p.val, q.src (labels (lists y) (ofLex e).1) = q.tgt (labels (lists y) (ofLex e).2) ∧
      q.tgt (labels (lists y) (ofLex e).1) = q.src (labels (lists y) (ofLex e).2)) (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) E h t r s) (hd : D.card = 1) (v : Fin (n + 1)) :
    2 * activeColours p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
        activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v +
          min (activeMesons p (rowsOf q f (labels (lists y))) (nextAll (cutAll f y)) v) 1 ≤
      mesonOrder q f p (nextAll y) (labels (lists y)) + 2 :=
  meson_active_le (x := cutAll f y) (y v).cut_mesonic (owner_nextAll y) (nextAll_cut y) ho hg
    fun F hF _ _ ha hb => hl.eq_of_adj_single hg hd v F hF ha hb

end Tuple

/-- **M4 (b) with a defect and mesons for `s ≥ 2`.** Let the defect have at least two topological directions normal to
it. Then the bound holds at all vertices, also at those in the bulk, for every matching with vertices of both kinds
which contributes to the vector field on the coupling of the defect. For the graphs with all vertices on the defect it
is `meson_spectators` for the theory on the defect. -/
theorem meson_spectators_defectTerm {ι κ C : Type} {f : C} {h t r s n : ℕ} {q : Types ι C} {q' : Types κ C} {R : Type}
    [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} (hq : Opposite q G)
    (hq' : Opposite q' A) (hs : 2 ≤ s) (D : Finset (Fin (n + 1))) {y : Fin (n + 1) → TraceWord (q.sum q') (h+r)}
    (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R) (p : Matching (owner (lists y)))
    (h0 : defectTerm G A D y u c p ≠ 0) (v : Fin (n + 1)) :
    2 * activeColours p (rowsOf (q.sum q') f (labels (lists y))) (nextAll (cutAll f y)) v +
        activeMesons p (rowsOf (q.sum q') f (labels (lists y))) (nextAll (cutAll f y)) v +
          min (activeMesons p (rowsOf (q.sum q') f (labels (lists y))) (nextAll (cutAll f y)) v) 1 ≤
      mesonOrder (q.sum q') f p (nextAll y) (labels (lists y)) + 2 := by
  obtain ⟨hg, hl, hd⟩ := single_of_defectTerm hs D y u c p h0
  refine meson_spectators_single (fun e he => opposite_jointPair hq hq' (internal (owner (lists y)) D e) _ _ ?_) hg hl
    hd v
  -- a pair which is zero makes the term zero
  intro h1
  refine h0 ?_
  have h2 : wickFactor (oddPlaces (Sum.elim G.odd A.odd) (labels (lists y)))
      (Pairing.Defect.Intrinsic.pair G A D (owner (lists y)) (labels (lists y))) p = 0 := by
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero he ?_)
    rw [pair_eq D _ _ (p.prop.ordered e he).ne]
    exact h1
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D (graph p) (colors D (owner (lists y)) (labels (lists y)) p) h t r s
  · refine (dite_eq_left hp).trans (smul_eq_zero_of_left ?_ _)
    exact mul_eq_zero_of_right _ h2
  · exact dite_eq_right hp

end HTProof.Uniform
end

module

public import HTProof.Strings.ActiveWords
public import HTProof.Uniform.MatchingSum
public import HTProof.Uniform.Tuples
public import HTProof.Universal.CutVertices
public import HTProof.Universal.DefectReflection

/-!
# Spectators: the words without letters in pairs

Layer F, for statements M4 (b) and M6 of `SPEC.md`, section 8. Products of words are placed at the vertices of a
graph, which is given by a matching `p` of the letters, and `σ` maps every letter to the next one of its word. The
number of the words at the vertex `v` with letters in pairs is `activeWords p σ v`. The other words at `v` are
spectators.

* `activeWords_le`: for a Laman graph `activeWords p σ v ≤ genus p σ + 1` for every vertex `v`. So in genus zero at
  most one word of each vertex has letters in pairs.
* `activeWords_le_defect`: for a connected tight graph with a defect this holds for every vertex on the defect.
* `activeWords_le_single`: for such a graph it holds for every vertex if exactly one vertex is on the defect.
* `exists_bulk_vertex`: if two vertices are on the defect, the bound can fail for a vertex in the bulk. There are
  examples for every codimension of the defect. This is a statement about graphs. If a topological direction is normal
  to the defect, the integrals of these examples are zero. If there are at least two such directions, the integrals of
  all graphs for which the bound fails are zero, see `DefectSpectators.lean`.

The bound holds for every vertex which does not disconnect the graph (`activeWords_le_of_not_cut`). By
`Universal/CutVertices.lean` this is true for the vertices in the first three theorems. The theorems with `nextAll` in
their names are the same statements for a tuple of products of words.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Graph
open Pairing.Operator.JetWord (owner)

variable {n l H T h t r s : ℕ}

section Matching

variable {w : Fin l → Fin (n + 1)} (p : Matching w) (σ : Perm (Fin l))

/-- **The number of the words at the vertex `v` with letters in pairs.** The words are the cycles of `σ`. -/
def activeWords (v : Fin (n + 1)) : ℕ :=
  Nat.card {z : Quot fun i j => j = σ i // ∃ i, Quot.mk _ i = z ∧ w i = v ∧ ∃ e ∈ p.val, i ∈ ends e}

/-- A letter is in a pair if and only if it is not its own partner. -/
theorem partner_ne_iff (i : Fin l) : Surface.partner (places p) i ≠ i ↔ ∃ e ∈ p.val, i ∈ ends e := by
  have h (a) : (ofLex (label p a)).1 < (ofLex (label p a)).2 := p.prop.ordered _ (label_mem p a)
  refine Surface.letter_cases (places p) (P := fun i => Surface.partner (places p) i ≠ i ↔ ∃ e ∈ p.val, i ∈ ends e)
    (fun a => ?_) (fun a => ?_) (fun k => ?_) i
  · rw [Surface.partner_start]
    exact iff_of_true (h a).ne' ⟨_, label_mem p a, Finset.mem_insert_self _ _⟩
  · rw [Surface.partner_finish]
    exact iff_of_true (h a).ne ⟨_, label_mem p a, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · rw [Surface.partner_rest]
    refine iff_of_false (fun h => h rfl) ?_
    rintro ⟨e, he, hk⟩
    exact (Finset.mem_filter.mp ((unused p).orderEmbOfFin_mem rfl k)).2 e he hk

variable {p σ}

/-- **The bound for a vertex which does not disconnect the graph.** The hypothesis `hv` says this as follows: a function
on the vertices with equal values at the two ends of every edge which avoids `v` is constant on the vertices other than
`v`. -/
theorem activeWords_le_of_not_cut (hσ : ∀ i, w (σ i) = w i) (v : Fin (n + 1))
    (hv : ∀ f : Fin (n + 1) → Prop, (∀ e, (graph p).src e ≠ v → (graph p).tgt e ≠ v →
      f ((graph p).src e) = f ((graph p).tgt e)) → ∀ x y, x ≠ v → y ≠ v → f x = f y) :
    activeWords p σ v ≤ genus p σ + 1 := by
  have h := Surface.card_active_le (places p) σ w hσ (Surface.letter_cases (places p)
    (P := fun i => Surface.partner (places p) i ≠ i → w (Surface.partner (places p) i) ≠ w i)
      (fun a _ => by rw [Surface.partner_start]; exact ((graph p).src_ne_tgt a).symm)
      (fun a _ => by rw [Surface.partner_finish]; exact (graph p).src_ne_tgt a)
      (fun k h => absurd (Surface.partner_rest _ k) h)) v fun f hf => hv f fun a h1 h2 => by
        have h3 := hf (Surface.start (places p) a) h1
        rw [Surface.partner_start] at h3
        exact h3 h2
  simp only [partner_ne_iff, Nat.card_fin] at h
  exact h

/-- **M4 (b).** If the graph of the matching is a Laman graph, at most `genus + 1` words of each vertex have letters in
pairs. The hypothesis `hσ` says that the letters of a word are at the same vertex. -/
theorem activeWords_le (hσ : ∀ i, w (σ i) = w i) (hl : (graph p).Laman H T) (v : Fin (n + 1)) :
    activeWords p σ v ≤ genus p σ + 1 :=
  activeWords_le_of_not_cut hσ v fun f hf _ _ hx hy => hl.eq_of_adj v f hf hx hy

variable {D : Finset (Fin (n + 1))} {C : Finset (Fin p.val.card)}

/-- **M4 (b) with a defect**, as in M6. If the graph of the matching is connected and tight, at most `genus + 1` words
of each vertex on the defect have letters in pairs. `D` is the set of the vertices on the defect, and `C` is the set
of the defect edges. -/
theorem activeWords_le_defect (hσ : ∀ i, w (σ i) = w i) (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) C h t r s) {v : Fin (n + 1)} (hv : v ∈ D) :
    activeWords p σ v ≤ genus p σ + 1 :=
  activeWords_le_of_not_cut hσ v fun f hf _ _ hx hy => hl.eq_of_adj hg hv f hf hx hy

/-- **One vertex on the defect.** Then the bound holds for every vertex, also for those in the bulk. -/
theorem activeWords_le_single (hσ : ∀ i, w (σ i) = w i) (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) C h t r s) (hd : D.card = 1) (v : Fin (n + 1)) :
    activeWords p σ v ≤ genus p σ + 1 :=
  activeWords_le_of_not_cut hσ v fun f hf _ _ hx hy => hl.eq_of_adj_single hg hd v f hf hx hy

end Matching

/-! ## Tuples of products of words -/

section Tuple

variable {ι A : Type} {q : Types ι A} {K : ℕ} (x : Fin (n + 1) → TraceWord q K) {p : Matching (owner (lists x))}

/-- **M4 (b)** for a product of words at every vertex. -/
theorem activeWords_nextAll_le (hl : (graph p).Laman H T) (v : Fin (n + 1)) :
    activeWords p (nextAll x) v ≤ genus p (nextAll x) + 1 := activeWords_le (owner_nextAll x) hl v

variable {D : Finset (Fin (n + 1))} {C : Finset (Fin p.val.card)}

/-- The bound for the vertices on a defect, for a product of words at every vertex. -/
theorem activeWords_nextAll_le_defect (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) C h t r s) {v : Fin (n + 1)} (hv : v ∈ D) :
    activeWords p (nextAll x) v ≤ genus p (nextAll x) + 1 := activeWords_le_defect (owner_nextAll x) hg hl hv

/-- The bound for every vertex if exactly one vertex is on a defect, for a product of words at every vertex. -/
theorem activeWords_nextAll_le_single (hg : (graph p).Connected)
    (hl : Graph.Defect.Intrinsic.Laman D (graph p) C h t r s) (hd : D.card = 1) (v : Fin (n + 1)) :
    activeWords p (nextAll x) v ≤ genus p (nextAll x) + 1 := activeWords_le_single (owner_nextAll x) hg hl hd v

end Tuple

/-! ## A vertex in the bulk -/

/-- **The bound can fail for a vertex in the bulk**, for every defect of codimension `r + s ≥ 1`. The graph is the
path with `r + s` vertices in the bulk and with both ends on the defect. Every vertex has four letters. The pairs join
the last letter of each vertex to the first letter of the next one. The vertex 1 has two words with two letters each,
and every other vertex has one word. So both words of the vertex 1 have a letter in a pair, and the genus is zero. For
`s ≥ 1` the integral of the graph is zero by `relativePoly_reflection`, because the number of its edges and vertices in
the bulk is odd. For `s = 0` nothing is said about the integral. -/
theorem exists_bulk_vertex (hc : 0 < r + s) : ∃ (n l : ℕ) (w : Fin l → Fin (n + 1)) (p : Matching w)
    (σ : Perm (Fin l)) (D : Finset (Fin (n + 1))) (v : Fin (n + 1)), (∀ i, w (σ i) = w i) ∧ (graph p).Connected ∧
      0 < (unused p).card ∧ Graph.Defect.Intrinsic.Laman D (graph p) ∅ h t r s ∧ v ∉ D ∧ genus p σ = 0 ∧
        activeWords p σ v = 2 ∧
          (0 < s → ∀ (k : ℕ) (u : Fin k → Fin p.val.card × Fin (h+r)),
            Graph.Defect.Intrinsic.relativePoly D (graph p) u t s = 0) := by
  obtain ⟨c, hc⟩ : ∃ c, r + s = c + 1 := ⟨r + s - 1, by omega⟩
  -- the letters `(v, 0), …, (v, 3)` are at the vertex `v`
  let N : Fin (c + 3) × Fin 4 ≃ Fin ((c + 3) * 4) := finProdFinEquiv
  have hN (x) : (N x : ℕ) = x.2 + 4 * x.1 := rfl
  let w : Fin ((c + 3) * 4) → Fin (c + 3) := Prod.fst ∘ N.symm
  have hw (v j) : w (N (v, j)) = v := congrArg Prod.fst (N.symm_apply_apply (v, j))
  -- the pairs
  let f : Fin (c + 2) → Edge ((c + 3) * 4) := fun i => toLex (N (i.castSucc, 3), N (i.succ, 0))
  have hf : ∀ e ∈ Finset.univ.image f, ∃ i, f i = e := fun e he => by simpa using he
  let p : Matching w := ⟨Finset.univ.image f, by
    intro e he
    obtain ⟨i, rfl⟩ := hf e he
    exact Fin.lt_def.mpr (by simp [f, hN]; omega), by
    intro e he
    obtain ⟨i, rfl⟩ := hf e he
    change w (N (i.castSucc, 3)) ≠ w (N (i.succ, 0))
    rw [hw, hw]
    exact Fin.castSucc_lt_succ.ne, by
    intro e he e' he' h
    obtain ⟨i, rfl⟩ := hf e he
    obtain ⟨j, rfl⟩ := hf e' he'
    have h1 : j ≠ i := fun h' => h (h' ▸ rfl)
    simp [f, ends, N.injective.eq_iff, h1]⟩
  -- the words: two at the vertex 1, and one at every other vertex
  let π : Fin (c + 3) → Perm (Fin 4) := fun v => if v = 1 then Equiv.swap 0 1 * Equiv.swap 2 3 else finRotate 4
  let σ : Perm (Fin ((c + 3) * 4)) := N.permCongr (Equiv.prodShear (Equiv.refl _) π)
  have hσ (v j) : σ (N (v, j)) = N (v, π v j) := by simp [σ]
  have hs (i) : w (σ i) = w i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := N.surjective i
    rw [hσ, hw, hw]
  have hg : (graph p).Connected := by
    have h1 (i : Fin (c + 2)) : (graph p).Adj i.castSucc i.succ := by
      obtain ⟨a, ha⟩ := label_surj p (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
      exact ⟨a, .inl ⟨(congrArg (fun e : Edge _ => w (ofLex e).1) ha).trans (hw _ 3),
        (congrArg (fun e : Edge _ => w (ofLex e).2) ha).trans (hw _ 0)⟩⟩
    have h2 (v : Fin (c + 3)) : Relation.ReflTransGen (graph p).Adj 0 v := by
      induction v using Fin.induction with
      | zero => exact .refl
      | succ i ih => exact ih.tail (h1 i)
    have : Std.Symm (graph p).Adj := ⟨fun _ _ h => h.imp fun _ => Or.symm⟩
    exact fun u v => (Std.Symm.symm _ _ (h2 u)).trans (h2 v)
  have hk : 0 < (unused p).card := by
    refine Finset.card_pos.mpr ⟨N (0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩⟩
    obtain ⟨i, rfl⟩ := hf e he
    simp [f, ends, N.injective.eq_iff]
  have hi : Function.Injective f := fun i j h => by simpa [f, N.injective.eq_iff] using h
  have he (A : Finset (Fin (c + 3))) : ((graph p).edgeSet A).card =
      ∑ i : Fin (c + 2), if i.castSucc ∈ A ∧ i.succ ∈ A then 1 else 0 := by
    classical
    rw [← cut_inner_card A p]
    refine (Finset.card_filter (internal w A) (Finset.univ.image f)).trans ?_
    rw [Finset.sum_image hi.injOn]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    change w (N (i.castSucc, 3)) ∈ A ∧ w (N (i.succ, 0)) ∈ A ↔ _
    rw [hw, hw]
  refine ⟨c + 2, _, w, p, σ, {0, Fin.last (c + 2)}, 1, hs, hg, hk,
    Graph.Defect.Intrinsic.laman_path hc (Nat.succ_pos c) he, by simp [Fin.ext_iff], ?_, ?_, fun h0 k u => ?_⟩
  · have h1 : cycleCount σ ≤ c + 4 := by
      let m : Fin ((c + 3) * 4) → Quot fun i j => j = σ i := Quot.mk _
      have h2 (v j) : m (N (v, π v j)) = m (N (v, j)) := by
        rw [← hσ]
        exact (Quot.sound (r := fun i j => j = σ i) rfl).symm
      let g : Option (Fin (c + 3)) → Quot fun i j => j = σ i := fun o => o.elim (m (N (1, 2))) fun v => m (N (v, 0))
      have h3 : Function.Surjective g := by
        intro z
        obtain ⟨k, rfl⟩ := Quot.exists_rep z
        obtain ⟨⟨v, j⟩, rfl⟩ := N.surjective k
        by_cases hv : v = 1
        · subst hv
          fin_cases j
          exacts [⟨some 1, rfl⟩, ⟨some 1, (h2 1 0).symm⟩, ⟨none, rfl⟩, ⟨none, (h2 1 2).symm⟩]
        · refine ⟨some v, ?_⟩
          have h4 (j) : m (N (v, finRotate 4 j)) = m (N (v, j)) := by simpa only [π, ite_eq_right hv] using h2 v j
          fin_cases j
          exacts [rfl, (h4 0).symm, ((h4 1).trans (h4 0)).symm, ((h4 2).trans ((h4 1).trans (h4 0))).symm]
      rw [cycleCount_card]
      simpa using Nat.card_le_card_of_surjective g h3
    have h2 := genus_count hs (fun v => ⟨N (v, 0), hw v 0⟩) hg
    have h3 := cycleCount_pos hk (newWords p σ)
    have h4 : p.val.card = c + 2 := (Finset.card_image_of_injective _ hi).trans (Finset.card_fin _)
    omega
  · -- the letters 0 and 3 of the vertex 1 are in pairs, and they are in different words
    have h1 (k) : (w k = 1 ∧ ∃ e ∈ p.val, k ∈ ends e) ↔ k = N (1, 0) ∨ k = N (1, 3) := by
      constructor
      · obtain ⟨⟨v, j⟩, rfl⟩ := N.surjective k
        rw [hw]
        rintro ⟨rfl, e, he, h1⟩
        obtain ⟨i, rfl⟩ := hf e he
        simp only [f, ends, Finset.mem_insert, Finset.mem_singleton, ofLex_toLex, N.injective.eq_iff,
          Prod.mk.injEq] at h1 ⊢
        tauto
      · rintro (rfl | rfl)
        · exact ⟨hw _ _, f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0),
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · exact ⟨hw _ _, f 1, Finset.mem_image_of_mem f (Finset.mem_univ 1), Finset.mem_insert_self _ _⟩
    have h2 : Quot.mk (fun i j => j = σ i) (N (1, 0)) ≠ Quot.mk _ (N (1, 3)) := fun h => by
      have h3 := congrArg (Quot.lift (fun k => (N.symm k).1 = 1 ∧ (N.symm k).2 < 2) (by
        rintro k _ rfl
        obtain ⟨⟨v, j⟩, rfl⟩ := N.surjective k
        rw [hσ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        refine propext (and_congr_right fun hv : v = 1 => ?_)
        rw [show π v = Equiv.swap 0 1 * Equiv.swap 2 3 from ite_eq_left hv]
        dsimp only
        revert j
        decide)) h
      simp at h3
    simp only [activeWords, h1]
    refine Nat.card_eq_two_iff.mpr ⟨⟨Quot.mk _ (N (1, 0)), _, rfl, .inl rfl⟩,
      ⟨Quot.mk _ (N (1, 3)), _, rfl, .inr rfl⟩,
      fun h => h2 (congrArg Subtype.val h), Set.eq_univ_of_forall ?_⟩
    rintro ⟨_, k, rfl, rfl | rfl⟩ <;> simp
  · -- there are `c + 2` edges and `c + 1` vertices in the bulk
    let D : Finset (Fin (c + 3)) := {0, Fin.last (c + 2)}
    refine Graph.Defect.Intrinsic.relativePoly_reflection (D := D) h0 ?_ u
    have h1 : ((graph p).edgeSet D).card = 0 := by
      rw [he]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h1 => ?_
      simp only [D, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
        Fin.val_last] at h1
      omega
    have h2 : p.val.card = c + 2 := (Finset.card_image_of_injective _ hi).trans (Finset.card_fin _)
    have h3 := Finset.card_add_card_compl ((graph p).edgeSet D)
    have h4 := Finset.card_add_card_compl D
    have h5 : D.card = 2 := Finset.card_pair Fin.last_pos.ne
    rw [Fintype.card_fin] at h3 h4
    rw [Nat.odd_iff]
    omega

end HTProof.Uniform
end

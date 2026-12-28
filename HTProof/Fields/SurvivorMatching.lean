module

public import HTProof.Fields.MatchingLetters

/-!
# Pairings on the word left by the first contraction

Layer F, statement F1. The exterior sum in a nested contraction
runs over the original labels subject to disjointness. Compressing
the labels gives exactly the unrestricted sum over matchings of the
shorter word. Both edge order and the final output order are inherited.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n l k : ℕ} {w : Fin l → Fin (n+1)}

def embedEdge (u : Fin k ↪o Fin l) : Edge k ↪o Edge l :=
  OrderEmbedding.ofStrictMono (fun e => toLex (u (ofLex e).1,u (ofLex e).2)) (by
    intro i j h
    simpa [Prod.Lex.lt_iff] using h)

theorem ends_embed (u : Fin k ↪o Fin l) (e : Edge k) (i : Fin k) :
    u i ∈ ends (embedEdge u e) ↔ i ∈ ends e := by
  change u i ∈ ends (toLex (u (ofLex e).1,u (ofLex e).2)) ↔ _
  simp [ends]

theorem ends_preimage (u : Fin k ↪o Fin l) (e : Edge k) {i : Fin l}
    (hi : i ∈ ends (embedEdge u e)) : ∃ j ∈ ends e, u j = i := by
  change i ∈ ends (toLex (u (ofLex e).1,u (ofLex e).2)) at hi
  rw [ends,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨_,by simp [ends],rfl⟩
  · exact ⟨_,by simp [ends],rfl⟩

theorem legal_embed (r : Fin l → Fin n) (u : Fin k ↪o Fin l) (s : Finset (Edge k)) :
    Legal r (s.map (embedEdge u).toEmbedding) ↔ Legal (r ∘ u) s := by
  have hm (e) (he : e ∈ s) : embedEdge u e ∈ s.map (embedEdge u).toEmbedding :=
    Finset.mem_map.mpr ⟨_,he,rfl⟩
  constructor
  · intro h
    refine ⟨fun e he => u.lt_iff_lt.mp (h.ordered _ (hm e he)),
      fun e he => h.separate _ (hm e he), ?_⟩
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    exact fun i hi hj =>
      Finset.disjoint_left.mp (h.unique _ (hm _ he) _ (hm _ hf) ((embedEdge u).injective.ne hne))
        ((ends_embed u e i).mpr hi) ((ends_embed u f i).mpr hj)
  · intro h
    constructor
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      exact u.strictMono (h.ordered _ ha)
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      exact h.separate _ ha
    · intro e he f hf hne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨j,hj',rfl⟩ := ends_preimage u a hi
      exact Finset.disjoint_left.mp (h.unique a ha b hb (by rintro rfl; contradiction))
        hj' ((ends_embed u b j).mp hj)

theorem freeLabel_mem (p : Matching w) (i) : freeLabel p i ∈ unused p :=
  (unused p).orderEmbOfFin_mem rfl i

theorem freeLabel_surj (p : Matching w) {i} (hi : i ∈ unused p) :
    ∃ j, freeLabel p j = i := by
  obtain ⟨j,hj⟩ := ((unused p).orderIsoOfFin rfl).surjective ⟨i,hi⟩
  exact ⟨j,congrArg Subtype.val hj⟩

variable (B : Finset (Fin (n+1))) (p : Matching w)

abbrev Next := Matching (collapse B ∘ freeOwner p)

def expand (q : Next B p) : Outside B p := by
  refine ⟨⟨q.val.map (embedEdge (freeLabel p)).toEmbedding,
    (legal_embed (collapse B ∘ w) (freeLabel p) q.val).mpr q.prop⟩,?_⟩
  intro e he f hf
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hf
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,_,rfl⟩ := ends_preimage (freeLabel p) a hj
  exact (Finset.mem_filter.mp (freeLabel_mem p j)).2 e he hi

theorem expand_bijective : Function.Bijective (expand B p) := by
  constructor
  · intro a b hab
    exact Subtype.ext (Finset.map_injective (embedEdge (freeLabel p)).toEmbedding
      (congrArg (fun x : Outside B p => x.val.val) hab))
  intro b
  let u := (embedEdge (freeLabel p)).toEmbedding
  let s := b.val.val.preimage u u.injective.injOn
  have he : s.map u = b.val.val := by
    ext e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Finset.mem_preimage.mp hx
    intro h
    have hf (i) (hi : i ∈ ends e) : i ∈ unused p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a ha h' =>
        Finset.disjoint_left.mp (b.prop _ ha _ h) h' hi⟩
    obtain ⟨i,hi⟩ := freeLabel_surj p (hf (ofLex e).1 (by simp [ends]))
    obtain ⟨j,hj⟩ := freeLabel_surj p (hf (ofLex e).2 (by simp [ends]))
    have hx : u (toLex (i,j)) = e := by
      change toLex (freeLabel p i,freeLabel p j) = e
      rw [hi,hj]; rfl
    exact ⟨_,Finset.mem_preimage.mpr (hx.symm ▸ h),hx⟩
  have hl : Legal (collapse B ∘ w) (s.map u) := he.symm ▸ b.val.prop
  exact ⟨⟨s,(legal_embed _ _ _).mp hl⟩,Subtype.ext (Subtype.ext he)⟩

def survivorEquiv : Next B p ≃ Outside B p := Equiv.ofBijective _ (expand_bijective B p)

variable (q : Next B p)

theorem expand_card : (expand B p q).val.val.card = q.val.card := Finset.card_map _

theorem expand_label (i : Fin q.val.card) :
    label (expand B p q).val (Fin.cast (expand_card B p q).symm i) =
      embedEdge (freeLabel p) (label q i) := by
  let f := fun j => label (expand B p q).val (Fin.cast (expand_card B p q).symm j)
  let g := fun j => embedEdge (freeLabel p) (label q j)
  have hf := Finset.orderEmbOfFin_unique (expand_card B p q)
    (f := f) (fun _ => label_mem _ _) ((label _).strictMono.comp (Fin.castOrderIso (expand_card B p q).symm).strictMono)
  have hg := Finset.orderEmbOfFin_unique (expand_card B p q)
    (f := g) (fun j => Finset.mem_map.mpr ⟨_,label_mem q j,rfl⟩)
    ((embedEdge (freeLabel p)).strictMono.comp (label q).strictMono)
  exact congrFun (hf.trans hg.symm) i

theorem expand_graph {D : Sort*} (F : ∀ b, Graph (Bᶜ.card+1) b → D) :
    F _ (graph (expand B p q).val) = F _ (graph q) := by
  suffices ∀ m (G : Graph (Bᶜ.card+1) m) (hc : m = q.val.card),
      (∀ i, G.src (Fin.cast hc.symm i) = (graph q).src i) →
      (∀ i, G.tgt (Fin.cast hc.symm i) = (graph q).tgt i) → F m G = F _ (graph q) by
    apply this _ _ (expand_card B p q)
    · intro i
      simp only [graph,expand_label]
      rfl
    · intro i
      simp only [graph,expand_label]
      rfl
  rintro m G rfl hs ht
  have he : G = graph q := by
    have h₁ : G.src = (graph q).src := funext hs
    have h₂ : G.tgt = (graph q).tgt := funext ht
    cases G
    simp only at h₁ h₂
    subst_vars
    rfl
  rw [he]

theorem unused_expand (a : Inside w B) (b : Next B a.val) :
    unused (glue B ⟨a,expand B a.val b⟩) =
      (unused b).map (freeLabel a.val).toEmbedding := by
  ext i
  rw [Finset.mem_map]
  have hh (j) : freeLabel a.val j ∈ unused (glue B ⟨a,expand B a.val b⟩) ↔ j ∈ unused b := by
    have he := (Finset.mem_filter.mp (freeLabel_mem a.val j)).2
    change freeLabel a.val j ∈ unused _ ↔
      j ∈ Finset.univ.filter (fun i => ∀ e ∈ b.val, i ∉ ends e)
    rw [unused, Finset.mem_filter, Finset.mem_filter,
      and_iff_right (Finset.mem_univ _), and_iff_right (Finset.mem_univ _)]
    simp only [glue, expand, Finset.forall_mem_union, Finset.forall_mem_map]
    rw [and_iff_right he]
    exact forall_congr' fun e => forall_congr' fun _ => not_congr (ends_embed _ e j)
  constructor
  · intro hi
    have hf : i ∈ unused a.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e he => (Finset.mem_filter.mp hi).2 e (Finset.mem_union_left _ he)⟩
    obtain ⟨j,rfl⟩ := freeLabel_surj _ hf
    exact ⟨j,(hh j).mp hi,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact (hh j).mpr hj

end HTProof.Pairing
end

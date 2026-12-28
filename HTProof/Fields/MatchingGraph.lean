module

public import HTProof.Fields.Matching

/-!
# Ordered graphs of the two pairings

Layer F, statement F1. Cutting the pairing preserves the inherited
orders on the two edge sets. In particular functions of ordered
graphs, including their signs, may be evaluated before or after cutting.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n m l : ℕ} {w : Fin l → Fin n}

noncomputable def label (p : Matching w) := p.val.orderEmbOfFin rfl

theorem label_mem (p : Matching w) (i) : label p i ∈ p.val :=
  p.val.orderEmbOfFin_mem rfl i

theorem label_surj (p : Matching w) (e : Edge l) (h : e ∈ p.val) :
    ∃ i, label p i = e := by
  obtain ⟨i,hi⟩ := (p.val.orderIsoOfFin rfl).surjective ⟨e,h⟩
  exact ⟨i, congrArg Subtype.val hi⟩

noncomputable def graph (p : Matching w) : Graph n p.val.card where
  src i := w (ofLex (label p i)).1
  tgt i := w (ofLex (label p i)).2
  src_ne_tgt i := p.prop.separate _ (label_mem p i)

/-- In a connected graph every vertex `z` has a paired letter, if there is another vertex `v`. -/
theorem exists_paired (p : Matching w) (hg : (graph p).Connected) {z v : Fin n} (hz : z ≠ v) :
    ∃ e ∈ p.val, ∃ i ∈ ends e, w i = z := by
  obtain ⟨y, ⟨a, h | h⟩, _⟩ := (Relation.ReflTransGen.cases_head (hg z v)).resolve_left hz
  · exact ⟨_, label_mem p a, _, by simp [ends], h.1⟩
  · exact ⟨_, label_mem p a, _, by simp [ends], h.2⟩

variable (C : Finset (Fin n))

noncomputable def insideGraph (a : Inside w C) : Graph C.card a.val.val.card where
  src i := (innerVertex C).symm
    ⟨w (ofLex (label a.val i)).1, (a.prop _ (label_mem a.val i)).1⟩
  tgt i := (innerVertex C).symm
    ⟨w (ofLex (label a.val i)).2, (a.prop _ (label_mem a.val i)).2⟩
  src_ne_tgt i h := a.val.prop.separate _ (label_mem a.val i)
    (congrArg Subtype.val ((innerVertex C).symm.injective h))

variable (p : Matching w)

theorem label_internal (i) :
    internal w C (label p i) ↔ i ∈ (graph p).edgeSet C :=
  ((graph p).mem_edgeSet C i).symm

theorem cut_inner_mem (i) :
    label p i ∈ (cut C p).1.val.val ↔ i ∈ (graph p).edgeSet C := by
  change label p i ∈ p.val.filter (internal w C) ↔ _
  rw [Finset.mem_filter, and_iff_right (label_mem p i), label_internal]

theorem cut_outer_mem (i) :
    label p i ∈ (cut C p).2.val.val ↔ i ∈ ((graph p).edgeSet C)ᶜ := by
  change label p i ∈ p.val.filter (fun e => ¬internal w C e) ↔ _
  rw [Finset.mem_filter, and_iff_right (label_mem p i), label_internal, Finset.mem_compl]

private theorem label_card (s : Finset (Edge l)) (hs : s ⊆ p.val)
    (t : Finset (Fin p.val.card)) (ht : ∀ i, label p i ∈ s ↔ i ∈ t) :
    s.card = t.card := by
  symm
  refine Finset.card_bij (fun i _ => label p i) (fun i h => (ht i).mpr h)
    (fun _ _ _ _ h => (label p).injective h) ?_
  intro e he
  obtain ⟨i,rfl⟩ := label_surj p e (hs he)
  exact ⟨i,(ht i).mp he,rfl⟩

theorem cut_inner_card : (cut C p).1.val.val.card = ((graph p).edgeSet C).card :=
  label_card p _ (Finset.filter_subset _ _) _ (cut_inner_mem C p)

theorem cut_outer_card : (cut C p).2.val.val.card = ((graph p).edgeSet C)ᶜ.card :=
  label_card p _ (Finset.filter_subset _ _) _ (cut_outer_mem C p)

private theorem ordered_eq {k : ℕ} {A : Sort*} (F : ∀ b, Graph k b → A)
    {s : Finset (Edge l)} (G : Graph k m) (G' : Graph k s.card)
    (u : Fin m → Edge l) (hc : s.card = m) (hu : ∀ i, u i ∈ s) (hm : StrictMono u)
    (h : ∀ i j, u i = s.orderEmbOfFin rfl j →
      G.src i = G'.src j ∧ G.tgt i = G'.tgt j) : F m G = F s.card G' := by
  subst m
  have he := Finset.orderEmbOfFin_unique rfl hu hm
  have ht (i) := h i i (congrFun he i)
  have hs := funext fun i => (ht i).1
  have ht' := funext fun i => (ht i).2
  have : G = G' := by cases G; cases G'; congr
  rw [this]

theorem graph_inner {A : Sort*} (F : ∀ b, Graph C.card b → A) :
    F _ ((graph p).induced C) = F _ (insideGraph C (cut C p).1) := by
  refine ordered_eq F _ _ (fun i => label p ((graph p).innerEdge C i))
    (cut_inner_card C p) (fun i => (cut_inner_mem C p _).mpr ((graph p).innerEdge C i).prop)
    (fun _ _ h => (label p).strictMono (((graph p).innerEdge C).strictMono h)) ?_
  intro i j he
  change label p _ = label (cut C p).1.val j at he
  constructor <;> simp only [induced, insideGraph] <;> apply congrArg (innerVertex C).symm <;> apply Subtype.ext
  · exact congrArg (fun e : Edge l => w (ofLex e).1) he
  · exact congrArg (fun e : Edge l => w (ofLex e).2) he

theorem graph_outer {A : Sort*} (F : ∀ b, Graph (Cᶜ.card + 1) b → A) :
    F _ ((graph p).contract C) = F _ (graph (cut C p).2.val) := by
  refine ordered_eq F _ _ (fun i => label p ((graph p).outerEdge C i))
    (cut_outer_card C p) (fun i => (cut_outer_mem C p _).mpr ((graph p).outerEdge C i).prop)
    (fun _ _ h => (label p).strictMono (((graph p).outerEdge C).strictMono h)) ?_
  intro i j he
  exact ⟨congrArg (fun e : Edge l => collapse C (w (ofLex e).1)) he,
    congrArg (fun e : Edge l => collapse C (w (ofLex e).2)) he⟩

end HTProof.Pairing

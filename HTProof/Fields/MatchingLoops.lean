module

public import HTProof.Fields.MatchingGraph
public import HTProof.Universal.GraphLoops

/-!
# Connectivity and powers of the loop parameter

Layer F, statement F1. When the inner graph is connected, connectivity
of the full graph is equivalent to connectivity of the quotient. The
cycle ranks add. Both results include the one-vertex quotient.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph Relation
open scoped Classical

variable {n m l H T : ℕ} {w : Fin l → Fin n}
variable (G : Graph n m) (C : Finset (Fin n))

theorem connected_fibre (hi : (G.induced C).Connected) {x y : Fin n}
    (he : collapse C x = collapse C y) : ReflTransGen G.Adj x y := by
  rcases (collapse_eq C).mp he with h|⟨hx,hy⟩
  · rw [h]
  let f := fun i => (innerVertex C i).val
  have ha {u v} (h : (G.induced C).Adj u v) : G.Adj (f u) (f v) := by
    obtain ⟨e,he⟩ := h
    refine ⟨G.innerEdge C e, ?_⟩
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [induced, f]
  have h (u v) : ReflTransGen G.Adj (f u) (f v) := by
    have hu := hi u v
    induction hu with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (ha h)
  simpa only [f, OrderIso.apply_symm_apply] using
    h ((innerVertex C).symm ⟨x,hx⟩) ((innerVertex C).symm ⟨y,hy⟩)

theorem connected_of_contract (hi : (G.induced C).Connected) (ho : (G.contract C).Connected) :
    G.Connected := by
  intro x y
  have lift {u v} (h : (G.contract C).Adj u v) :
      ∃ a b, collapse C a = u ∧ collapse C b = v ∧ G.Adj a b := by
    obtain ⟨e,h⟩ := h
    let i := (G.outerEdge C e).val
    rcases h with h|h
    · exact ⟨G.src i, G.tgt i, h.1, h.2, i, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨G.tgt i, G.src i, h.2, h.1, i, .inr ⟨rfl,rfl⟩⟩
  have h (v) (hv : ReflTransGen (G.contract C).Adj (collapse C x) v) :
      ∀ z, collapse C z = v → ReflTransGen G.Adj x z := by
    induction hv with
    | refl => exact fun _ h => connected_fibre G C hi h.symm
    | tail _ h ih =>
      obtain ⟨a,b,ha,hb,hab⟩ := lift h
      exact fun _ he => ((ih a ha).tail hab).trans (connected_fibre G C hi (hb.trans he.symm))
  exact h _ (ho _ _) y rfl

theorem loops_cut (hi : (G.induced C).Connected) (ho : (G.contract C).Connected) :
    loops n m = loops C.card (G.edgeSet C).card +
      loops (Cᶜ.card + 1) (G.edgeSet C)ᶜ.card := by
  have hv := Finset.card_add_card_compl C
  have he := Finset.card_add_card_compl (G.edgeSet C)
  rw [Fintype.card_fin] at hv he
  have h₁ := edge_bound _ hi
  have h₂ := edge_bound _ ho
  unfold loops
  omega

variable {R : Type} [Ring R]

def accepts (H T : ℕ) (Q : ∀ b, Graph (Cᶜ.card + 1) b → Prop) : Prop :=
  G.Connected ∧ (G.edgeSet C).Nonempty ∧ (G.induced C).Laman H T ∧ Q _ (G.contract C)

def acceptsPair (H T : ℕ) (Q : ∀ b, Graph (Cᶜ.card + 1) b → Prop)
    (a : Inside w C) (b : Outside C a.val) : Prop :=
  a.val.val.Nonempty ∧ (insideGraph C a).Laman H T ∧
    (graph b.val).Connected ∧ Q _ (graph b.val)

theorem accepts_cut (hd : 0 < H + T) (Q : ∀ b, Graph (Cᶜ.card + 1) b → Prop)
    (p : Matching w) :
    accepts (graph p) C H T Q ↔ acceptsPair C H T Q (cut C p).1 (cut C p).2 := by
  unfold accepts acceptsPair
  rw [← graph_inner C p (fun _ F => F.Laman H T), ← graph_outer C p (fun _ F => F.Connected),
    ← graph_outer C p Q, ← Finset.card_pos, ← Finset.card_pos, cut_inner_card]
  constructor
  · rintro ⟨hg,he,hl,hq⟩
    obtain ⟨e,he'⟩ := Finset.card_pos.mp he
    have hc := ((graph p).mem_edgeSet C e).mp he'
    exact ⟨he,hl,(graph p).connected_contract C hg ⟨_,hc.1⟩,hq⟩
  · rintro ⟨he,hl,hg,hq⟩
    exact ⟨connected_of_contract _ _ (hl.connected hd he) hg,he,hl,hq⟩

/-- The weighted change of summation, with any further condition on
the outer graph. Taking Q to be the Laman condition gives the domain
of the quadratic relation, and taking Q to be true allows all quotients. -/
theorem sum_connected (hd : 0 < H + T) (Q : ∀ b, Graph (Cᶜ.card + 1) b → Prop)
    (hbar : R) (F : Matching w → R) :
    (∑ p, if accepts (graph p) C H T Q then hbar ^ loops n p.val.card * F p else 0) =
      ∑ a : Inside w C, ∑ b : Outside C a.val,
        if acceptsPair C H T Q a b then hbar ^ loops C.card a.val.val.card *
          (hbar ^ loops (Cᶜ.card + 1) b.val.val.card * F (glue C ⟨a,b⟩)) else 0 := by
  let inst : ∀ a : Inside w C, Fintype (Outside C a.val) := fun _ => inferInstance
  rw [← Fintype.sum_sigma' (α := fun a : Inside w C => Outside C a.val)]
  rw [← (cutEquiv C w).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = if acceptsPair C H T Q (cut C p).1 (cut C p).2 then _ else _
  rw [← accepts_cut C hd Q p]
  split
  · next h =>
      have hi := h.2.2.1.connected hd (Finset.card_pos.mpr h.2.1)
      obtain ⟨e,he⟩ := h.2.1
      have hc := ((graph p).mem_edgeSet C e).mp he
      have ho := (graph p).connected_contract C h.1 ⟨_,hc.1⟩
      change _ = hbar ^ loops C.card (cut C p).1.val.val.card *
        (hbar ^ loops (Cᶜ.card + 1) (cut C p).2.val.val.card * F (glue C (cut C p)))
      rw [glue_cut, cut_inner_card, cut_outer_card, loops_cut (graph p) C hi ho, pow_add, mul_assoc]
  · rfl

end HTProof.Pairing

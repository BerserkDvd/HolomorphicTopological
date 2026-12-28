module

public import HTProof.Universal.GraphContract

/-!
# Splitting a pairing

Layer F, statement F1. Keep the original names of all letters. The
smaller label comes first in each pair. Edges are ordered by the
lexicographic order of the two labels. Parallel edges are distinct.

The inner pairing uses letters in the marked block. The outer pairing
uses the remaining letters, with the marked block collapsed. Thus no
pair of the outer pairing can have both ends in the block.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {l n : ℕ} {w : Fin l → Fin n}

abbrev Edge (l : ℕ) := Fin l ×ₗ Fin l

def ends (e : Edge l) : Finset (Fin l) := {(ofLex e).1, (ofLex e).2}

structure Legal (w : Fin l → Fin n) (p : Finset (Edge l)) : Prop where
  ordered : ∀ e ∈ p, (ofLex e).1 < (ofLex e).2
  separate : ∀ e ∈ p, w (ofLex e).1 ≠ w (ofLex e).2
  unique : ∀ e ∈ p, ∀ f ∈ p, e ≠ f → Disjoint (ends e) (ends f)

abbrev Matching (w : Fin l → Fin n) := {p : Finset (Edge l) // Legal w p}

def internal (w : Fin l → Fin n) (C : Finset (Fin n)) (e : Edge l) : Prop :=
  w (ofLex e).1 ∈ C ∧ w (ofLex e).2 ∈ C

abbrev Inside (w : Fin l → Fin n) (C : Finset (Fin n)) :=
  {p : Matching w // ∀ e ∈ p.val, internal w C e}

abbrev Outside (C : Finset (Fin n)) (p : Matching w) :=
  {q : Matching (collapse C ∘ w) //
    ∀ e ∈ p.val, ∀ f ∈ q.val, Disjoint (ends e) (ends f)}

abbrev Nested (w : Fin l → Fin n) (C : Finset (Fin n)) :=
  Σ p : Inside w C, Outside C p.val

variable (C : Finset (Fin n))

theorem not_internal (q : Matching (collapse C ∘ w)) {e : Edge l} (he : e ∈ q.val) :
    ¬internal w C e := fun h => q.prop.separate e he ((collapse_eq C).mpr (.inr h))

noncomputable def cut (p : Matching w) : Nested w C := by
  let a := p.val.filter (internal w C)
  let b := p.val.filter (fun e => ¬internal w C e)
  have h₁ : a ⊆ p.val := Finset.filter_subset _ _
  have h₂ : b ⊆ p.val := Finset.filter_subset _ _
  have ha : Legal w a :=
    ⟨fun e h => p.prop.ordered e (h₁ h), fun e h => p.prop.separate e (h₁ h),
      fun e h f k => p.prop.unique e (h₁ h) f (h₁ k)⟩
  have hb : Legal (collapse C ∘ w) b := by
    refine ⟨fun e h => p.prop.ordered e (h₂ h), ?_,
      fun e h f k => p.prop.unique e (h₂ h) f (h₂ k)⟩
    intro e h he
    exact (collapse_eq C).mp he |>.elim (p.prop.separate e (h₂ h)) (Finset.mem_filter.mp h).2
  refine ⟨⟨⟨a,ha⟩,fun _ h => (Finset.mem_filter.mp h).2⟩, ⟨⟨b,hb⟩,?_⟩⟩
  intro e h f k
  exact p.prop.unique e (h₁ h) f (h₂ k) (by
    rintro rfl
    exact (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2)

def glue (t : Nested w C) : Matching w := by
  obtain ⟨⟨p,_⟩,⟨q,h⟩⟩ := t
  refine ⟨p.val ∪ q.val, ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_union.mp he).elim (p.prop.ordered e) (q.prop.ordered e)
  · intro e he
    exact (Finset.mem_union.mp he).elim (p.prop.separate e)
      (fun k h' => q.prop.separate e k (congrArg (collapse C) h'))
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
    · exact p.prop.unique e he f hf hne
    · exact h e he f hf
    · exact (h f hf e he).symm
    · exact q.prop.unique e he f hf hne

theorem glue_cut (p : Matching w) : glue C (cut C p) = p := by
  apply Subtype.ext
  exact Finset.filter_union_filter_not_eq (internal w C) p.val

theorem cut_glue (t : Nested w C) : cut C (glue C t) = t := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := t
  have ha : (p.val ∪ q.val).filter (internal w C) = p.val := by
    ext e
    rw [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right (fun he => not_internal C q he h.2),
      fun h => ⟨.inl h,hp e h⟩⟩
  have hb : (p.val ∪ q.val).filter (fun e => ¬internal w C e) = q.val := by
    ext e
    rw [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left (fun he => h.2 (hp e he)),
      fun h => ⟨.inr h,not_internal C q h⟩⟩
  generalize ht : cut C (glue C ⟨⟨p,hp⟩,⟨q,hq⟩⟩) = t
  have h₁ : t.1 = ⟨p,hp⟩ := by rw [← ht]; exact Subtype.ext (Subtype.ext ha)
  have h₂ : t.2.val.val = q.val := by rw [← ht]; exact hb
  obtain ⟨a,b⟩ := t
  change a = _ at h₁
  subst a
  exact congrArg (Sigma.mk _) (Subtype.ext (Subtype.ext h₂))

noncomputable def cutEquiv (w : Fin l → Fin n) : Matching w ≃ Nested w C :=
  ⟨cut C, glue C, glue_cut C, cut_glue C⟩

/-- Each pair of nested choices occurs once. There is no edge factorial. -/
theorem sum_cut {A : Type} [AddCommMonoid A] (F : Matching w → A) :
    ∑ p, F p = ∑ a : Inside w C, ∑ b : Outside C a.val, F (glue C ⟨a,b⟩) := by
  let inst : ∀ a : Inside w C, Fintype (Outside C a.val) := fun _ => inferInstance
  rw [← ((cutEquiv C w).symm.sum_comp F), Fintype.sum_sigma]
  rfl

end HTProof.Pairing

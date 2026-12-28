module

public import HTProof.Fields.MatchingGraph
public import HTProof.Fields.TotalDerivatives

/-!
# The letters belonging to a pairing

Layer F, statements F1 and F2. Identify the ordered letters of the
inputs with the sources, targets, and free letters of a matching.
The free letters retain their original order.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial

variable {n l H : ℕ} {w : Fin l → Fin (n+1)} (p : Matching w)

def unused : Finset (Fin l) :=
  Finset.univ.filter fun i => ∀ e ∈ p.val, i ∉ ends e

noncomputable def freeLabel := (unused p).orderEmbOfFin rfl

abbrev Positions := Letter p.val.card (Fin (unused p).card)

noncomputable def position : Positions p → Fin l :=
  Sum.elim (fun e => (ofLex (label p e)).1)
    (Sum.elim (fun e => (ofLex (label p e)).2) (freeLabel p))

theorem position_bijective : Function.Bijective (position p) := by
  have hu (i j) {a : Fin l} (ha : a ∈ ends (label p i)) (ha' : a ∈ ends (label p j)) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp
      (p.prop.unique _ (label_mem p i) _ (label_mem p j) ((label p).injective.ne h)) ha ha'
  have hf (i j) : freeLabel p i ∉ ends (label p j) :=
    (Finset.mem_filter.mp ((unused p).orderEmbOfFin_mem rfl i)).2 _ (label_mem p j)
  have h₁ (i) : (ofLex (label p i)).1 ∈ ends (label p i) := by simp [ends]
  have h₂ (i) : (ofLex (label p i)).2 ∈ ends (label p i) := by simp [ends]
  have hne (i j) : (ofLex (label p i)).1 ≠ (ofLex (label p j)).2 := by
    intro h
    have hij := hu i j (h₁ i) (h.symm ▸ h₂ j)
    subst j
    exact (p.prop.ordered _ (label_mem p i)).ne h
  constructor
  · rintro (i|i|i) (j|j|j) h <;> simp only [position, Sum.elim_inl, Sum.elim_inr] at h
    · rw [hu i j (h₁ i) (h.symm ▸ h₁ j)]
    · exact (hne i j h).elim
    · exact (hf j i (h ▸ h₁ i)).elim
    · exact (hne j i h.symm).elim
    · rw [hu i j (h₂ i) (h.symm ▸ h₂ j)]
    · exact (hf j i (h ▸ h₂ i)).elim
    · exact (hf i j (h.symm ▸ h₁ j)).elim
    · exact (hf i j (h.symm ▸ h₂ j)).elim
    · rw [(freeLabel p).injective h]
  · intro i
    by_cases h : i ∈ unused p
    · obtain ⟨j,hj⟩ := ((unused p).orderIsoOfFin rfl).surjective ⟨i,h⟩
      exact ⟨.inr (.inr j), congrArg Subtype.val hj⟩
    simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and] at h
    push Not at h
    obtain ⟨e,he,hi⟩ := h
    obtain ⟨j,rfl⟩ := label_surj p e he
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hi
    exact hi.elim (fun h => ⟨.inl j,h.symm⟩) (fun h => ⟨.inr (.inl j),h.symm⟩)

noncomputable def places : Fin l ≃ Positions p :=
  (Equiv.ofBijective (position p) (position_bijective p)).symm

noncomputable def freeOwner : Fin (unused p).card → Fin (n+1) := w ∘ freeLabel p

theorem places_vertex (i : Fin l) :
    w i = Sum.elim (graph p).src (Sum.elim (graph p).tgt (freeOwner p)) (places p i) := by
  obtain ⟨j,rfl⟩ := (places p).symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases j with e|e|j <;> rfl

noncomputable def arrange : Jets (Fin l) H →ₐ[ℂ] Jets (Positions p) H :=
  rename (Prod.map (places p) id)

variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

noncomputable def freeLetters (L : Letters d l) : Letters d (unused p).card where
  jet j := L.jet (freeLabel p j)
  step j := L.step (freeLabel p j)

end HTProof.Pairing

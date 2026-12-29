module

public import HTProof.Fields.SlotTransport
public import HTProof.Fields.SurvivorOrders
public import HTProof.Fields.WickBracket

/-!
# Feeding the output jets to a second Wick contraction

Layer F, statement F1. The first operation here is independent of
the exterior pairing. Its result is a polynomial on the surviving
letters, including the spectators. Contracting this polynomial
using the second matching is exactly the term in the U7 sum.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial

variable {n l H : ℕ} {w : Fin l → Fin (n+1)} (B : Finset (Fin (n+1)))
  (x : Inside w B) (y : Next B x.val)

/-- The polynomial passed to the next bracket. -/
def firstJet (T : ℕ) (P : Jets (Fin l) H) : Jets (Fin (unused x.val).card) H :=
  onBlock (insideGraph B x) T (B.orderEmbOfFin rfl).toEmbedding (freeOwner x.val)
    (arrange x.val P)

def viaSecond :
    Fin (unused x.val).card ≃
      Letter ((graph (joined B x y)).edgeSet B)ᶜ.card (Fin (unused (joined B x y)).card) :=
  (places y).trans (Equiv.sumCongr (nextIndex B x y).toEquiv
    (Equiv.sumCongr (nextIndex B x y).toEquiv (finalIndex B x y).toEquiv))

theorem viaSecond_apply (j) :
    viaSecond B x y j = along (outer_count B x y) (Fin.cast (final_count B x y)) (places y j) := by
  rw [viaSecond, Equiv.trans_apply]
  rcases places y j with i|i|i <;> rfl

theorem viaSecond_owner (j) :
    middleOwner (graph (joined B x y)) B (freeOwner (joined B x y)) (viaSecond B x y j) =
      freeOwner x.val j := by
  obtain ⟨i,rfl⟩ := (places y).symm.surjective j
  rw [viaSecond, Equiv.trans_apply, Equiv.apply_symm_apply]
  rcases i with i|i|i
  · exact congrArg (fun e : Edge l => w (ofLex e).1) (next_label B x y i)
  · exact congrArg (fun e : Edge l => w (ofLex e).2) (next_label B x y i)
  · exact congrArg w (final_label B x y i)

theorem viaSecond_slots (j) :
    mergeSlots (graph (joined B x y)) B
      (along (inner_count B x y) (viaSecond B x y) (places x.val j)) =
      places (joined B x y) j := by
  apply (places (joined B x y)).symm.injective
  rw [Equiv.symm_apply_apply]
  obtain ⟨i,rfl⟩ := (places x.val).symm.surjective j
  rw [Equiv.apply_symm_apply]
  rcases i with i|i|j
  · exact congrArg (fun e : Edge l => (ofLex e).1) (first_label B x y i)
  · exact congrArg (fun e : Edge l => (ofLex e).2) (first_label B x y i)
  · obtain ⟨i,rfl⟩ := (places y).symm.surjective j
    have hv : ∀ k, along (inner_count B x y) (viaSecond B x y) (.inr (.inr k)) =
        .inr (.inr (viaSecond B x y k)) := fun _ => rfl
    rw [hv,viaSecond,Equiv.trans_apply,Equiv.apply_symm_apply]
    rcases i with i|i|i
    · exact congrArg (fun e : Edge l => (ofLex e).1) (next_label B x y i)
    · exact congrArg (fun e : Edge l => (ofLex e).2) (next_label B x y i)
    · exact final_label B x y i

theorem arrange_both (P : Jets (Fin l) H) :
    arrange (joined B x y) P =
      rename (Prod.map (mergeSlots (graph (joined B x y)) B) id)
        (rename (Prod.map (along (inner_count B x y) (viaSecond B x y)) id) (arrange x.val P)) := by
  rw [arrange,arrange,rename_rename,rename_rename]
  congr 2
  funext ⟨i,a⟩
  exact congrArg (fun j => (j,a)) (viaSecond_slots B x y i).symm

theorem direct_wickJet (hx : x.val.val.Nonempty) (T : ℕ) (P : Jets (Fin l) H) :
    direct B (freeOwner (joined B x y)) (graph (joined B x y)) T (arrange (joined B x y) P) =
    rename (Prod.map (Fin.cast (final_count B x y)) id) (wickJet y T (firstJet B x T P)) := by
  have hm : 0 < (joined B x y).val.card :=
    Finset.card_pos.mpr (hx.mono (Finset.subset_union_left))
  rw [arrange_both, direct_merge _ _ _ hm, onBlock_along _ _ _ _ _ _ _
      (first_src B x y) (first_tgt B x y) (viaSecond_owner B x y)]
  let f := (finalIndex B x y).toEquiv
  have h := applyI_along (graph y) ((graph (joined B x y)).contract B)
    (freeOwner y) (collapse B ∘ freeOwner (joined B x y)) (outer_count B x y) f
    (next_src B x y) (next_tgt B x y) (final_owner B x y) T (arrange y (firstJet B x T P))
  have he : along (outer_count B x y) f ∘ places y = viaSecond B x y :=
    funext fun i => (viaSecond_apply B x y i).symm
  rw [arrange, rename_rename, Prod.map_comp_map, he, Function.id_comp] at h
  exact h

variable {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

/-- The value of a polynomial in the derivatives of the letters does not depend on the form in which
the number of the letters is written. -/
theorem realize_cast {k k' : ℕ} (e : k = k') (L : Letters d k) (L' : Letters d k')
    (h : ∀ i, L'.jet (Fin.cast e i) = L.jet i) (P : Jets (Fin k) H) :
    L'.realize (rename (Prod.map (Fin.cast e) id) P) = L.realize P := by
  subst k'
  have he : L' = L := by
    have h₁ : L'.jet = L.jet := funext h
    cases L'
    cases L
    congr
  subst L'
  rw [show Prod.map (Fin.cast (rfl : k = k)) (id : Fin H → Fin H) = id from rfl,rename_id]
  rfl

theorem direct_realize (hx : x.val.val.Nonempty) (L : Letters d l) (T : ℕ)
    (P : Jets (Fin l) H) :
    (freeLetters (joined B x y) L).realize
      (direct B (freeOwner (joined B x y)) (graph (joined B x y)) T (arrange (joined B x y) P)) =
    (freeLetters y (freeLetters x.val L)).realize (wickJet y T (firstJet B x T P)) := by
  rw [direct_wickJet B x y hx]
  exact realize_cast (final_count B x y) (freeLetters y (freeLetters x.val L))
    (freeLetters (joined B x y) L) (fun i => congrArg L.jet (final_label B x y i)) _

end HTProof.Pairing
end

module

public import HTProof.Fields.InsertionBlock
public import HTProof.Fields.TaylorRectangle

/-!
# The family of nested Taylor coefficients

Layers F and D, statements F1 and D1. Supply two independent
tuples of indices for the exterior and interior inputs. On a
single labelled tuple a cut gives exactly the earlier theta block.
The two unary brackets vanish because no self-pair is allowed.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct Taylor
open scoped Classical

variable {ι R β M : Type} [Ring R] [Algebra ℂ R] {n k H T l : ℕ}

theorem Taylor.cutValue_card (K : Family β M) (e : Fin n → β)
    (B : Finset (Fin n)) (hB : B.card = k) :
    cutValue K e B = K Bᶜ.card k (e ∘ Bᶜ.orderEmbOfFin rfl) (e ∘ B.orderEmbOfFin hB) := by
  subst k
  rfl

namespace Operator.PairingData

open JetWord

variable (G : PairingData ι H T) (hd : 0 < H+T) (h z : R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)

def nested : Family β (In G.odd H ⊗[ℂ] R)
  | _,0,_,_ => 0
  | _,_+1,e,g => G.wordInsertion hd h z (X ∘ e) (v ∘ e) (c ∘ e)
      (X ∘ g) (v ∘ g) (c ∘ g)

theorem output_unary {w : Fin l → Fin 1} (a : Fin l → ι) (q : Matching w)
    (P : Jets (Fin l) H) : G.output a 1 q P = 0 := by
  have he : ¬ q.val.Nonempty := fun ⟨i,hi⟩ => q.prop.separate i hi (Subsingleton.elim _ _)
  simp [output,he]

theorem wordBracket_unary (x : Fin 1 → JetWord ι H) (t : Fin 1 → ℕ) (r : Fin 1 → R) :
    G.wordBracket hd x t r h = 0 := by
  rw [wordBracket,gradedBracket_word]
  exact Finset.sum_eq_zero fun p _ => by simp [gradedOutput,loopOutput,output_unary]

theorem nested_small (i j : ℕ) (e : Fin i → β) (g : Fin j → β)
    (hs : i = 0 ∨ j < 2) : G.nested hd h z X v c i j e g = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [nested]
    rcases hs with rfl | hs
    · rw [wordInsertion]
      exact Finset.sum_eq_zero fun s _ => G.wordBracket_unary hd h _ _ _
    · have : j = 0 := by omega
      subst j
      rw [wordInsertion_eq,letterInsertion]
      exact Finset.sum_eq_zero fun q _ => by simp [output_unary]

theorem nested_cut (e : Fin (n+1) → β) {B : Finset (Fin (n+1))} (hB : B.card = k+1)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T)) :
    let x := X ∘ e
    let w := JetWord.owner x
    cutValue (G.nested hd h z X v c) e B =
      G.thetaBlock w (labels x) (v ∘ e) (c ∘ e) h z hd hB
        (tensorJets (jets x ∘ sectionLabel w B)) (tensorJets (jets x ∘ sectionLabel w Bᶜ)) := by
  dsimp only
  rw [cutValue_card _ _ _ hB,nested]
  exact G.insertion_block hd h z (X ∘ e) (v ∘ e) (c ∘ e) _ _ hB (monotone_owner _)
    (reads_owner _) (by rw [count_owner]; exact fun i => hp (e i))

theorem nested_sum (e : Fin (n+1) → β) (hG : G.fields.Compatible) (hh : ∀ x, Commute h x)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (hr : ∀ i j, c i * c j = interchange (v i) (v j) • (c j * c i))
    (hz : ∀ i, z * c i = (-1 : ℂ)^v i • (c i * z)) :
    ∑ B, cutValue (G.nested hd h z X v c) e B = 0 := by
  refine Eq.trans ?_ (G.thetaSquare_zero (JetWord.owner (X ∘ e)) (labels (X ∘ e))
    (v ∘ e) (c ∘ e) h z hd (jets (X ∘ e)) hG (monotone_owner _)
    (by rw [count_owner]; exact fun i => hp (e i))
    (fun i j => hr (e i) (e j)) hh (fun i => hz (e i)))
  rw [thetaSquare]
  refine Finset.sum_congr rfl fun B _ => ?_
  split
  · exact G.nested_cut hd h z X v c e _ hp
  · rename_i he
    exact G.nested_small hd h z X v c _ _ _ _ (Or.inr (by
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]; decide))

end Operator.PairingData
end HTProof.Pairing
end

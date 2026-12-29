module

public import HTProof.Fields.JetWord

/-!
# The letters of a tuple of words

Layer F of `SPEC.md`. The letters of a tuple of words `x v` are listed in the order of the words
(`JetWord.index`), and `place x v i` is the position of the letter `i` of the word `v`.

* `JetWord.labelsOfWords`: new labels of all letters are the same as new labels of the letters of
  each word. `JetWord.labelsOfWords_update` describes the change of the label of one letter.
* `JetWord.prod_places`: a product over all letters is a product over the words and their letters.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.JetWord

open scoped Classical

variable {ν β : Type} {n H : ℕ} (x : Fin n → JetWord ν H)

/-- The labels of all letters of a tuple are the labels of the letters of each word. -/
def labelsOfWords : (∀ v, Fin (x v).len → β) ≃ (Fin (size x) → β) where
  toFun g i := g (owner x i) (ofLex (index x i)).2
  invFun f v := f ∘ place x v
  left_inv g := funext fun v => funext fun j => congrArg (fun p : Places x => g (ofLex p).1
    (ofLex p).2) ((index x).apply_symm_apply (toLex ⟨v, j⟩))
  right_inv f := funext fun i => congrArg f ((index x).symm_apply_apply i)

/-- The label of the letter `i` of the word `v`. -/
theorem labelsOfWords_place (g : ∀ v, Fin (x v).len → β) (v : Fin n) (i : Fin (x v).len) :
    labelsOfWords x g (place x v i) = g v i :=
  congrFun (congrFun ((labelsOfWords x).symm_apply_apply g) v) i

/-- A new label of the letter `i` of the word `v`. -/
theorem labelsOfWords_update (b : ∀ v, Fin (x v).len → β) (v : Fin n) (i : Fin (x v).len) (j : β) :
    Function.update (labelsOfWords x b) (place x v i) j =
      labelsOfWords x (Function.update b v (Function.update (b v) i j)) := by
  funext z
  obtain ⟨k, hz⟩ := place_surj x (rfl : owner x z = owner x z)
  generalize owner x z = u at k hz
  rw [← hz, labelsOfWords_place]
  rcases eq_or_ne u v with rfl | hu
  · rw [Function.update_self]
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne ((place_strict x u).injective.ne hk),
        labelsOfWords_place]
  · rw [Function.update_of_ne hu, Function.update_of_ne fun h => hu ?_, labelsOfWords_place]
    have h1 := congrArg (owner x) h
    rwa [owner_place, owner_place] at h1

/-- A product over all letters of a tuple is a product over the words and their letters. -/
@[to_additive /-- A sum over all letters of a tuple is a sum over the words and their letters. -/]
theorem prod_places {K : Type*} [CommMonoid K] (z : Fin (size x) → K) :
    ∏ i, z i = ∏ v, ∏ j, z (place x v j) :=
  ((index x).symm.toEquiv.prod_comp z).symm.trans
    (Fintype.prod_sigma fun q : Σ v, Fin (x v).len => z ((index x).symm (toLex q)))

end HTProof.Pairing.Operator.JetWord
end

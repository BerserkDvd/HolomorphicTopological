module

public import HTProof.Fields.LambdaWindow

/-!
# Replacing the word at one vertex

Layer F, for statement F2 of `SPEC.md`, section 4, for inputs with momenta. The letters of a tuple
`x` of words are written in the list of `LambdaWindow.lean`: the words before the vertex `v`, a word
`y`, and the words after `v`. `reads_updated`: this is the list of the letters of the tuple in which
the word at `v` is replaced by `y`. The letters before and after `v` are the same for all words `y`,
of any length.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Lambda

open MvPolynomial
open scoped Classical

variable {ι κ σ : Type} {H T n m k l : ℕ}

open Operator Operator.JetWord Function

variable {u : Fin k → Fin (n+1)} {w : Fin m → Fin (n+1)} {v : Fin (n+1)}
  (hu : ∀ i, u i < v) (hw : ∀ i, v < w i)

include hu hw in
/-- Let the vertices of the letters before the middle list be less than `v` and those of the letters
after it greater than `v`, each in weakly increasing order. Then the vertices of the letters of the
whole list are in weakly increasing order. -/
theorem owners_mono (h₁ : Monotone u) (h₂ : Monotone w) (l : ℕ) :
    Monotone (owners u v w l) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · intro h
    simp only [owners,join,Fin.append_left]
    exact h₁ h
  · rename_i i j
    induction j using Fin.addCases
    · simp [owners,join,(hu i).le]
    · rename_i j
      simp [owners,join,(hu i).le.trans (hw j).le]
  · intro h
    simp [Fin.le_def] at h
    omega
  · rename_i i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp [owners,join]
    · rename_i i j
      simp [owners,join,(hw j).le]
    · intro h
      simp [Fin.le_def] at h
      omega
    · intro h
      simp only [owners,join,Fin.append_right]
      exact h₂ (Nat.le_of_add_le_add_left (Nat.le_of_add_le_add_left h))

variable (x : Fin (n+1) → JetWord ι H) (y : JetWord ι H)
  (e : Fin k ↪o Fin (n+1)) (d : Fin m ↪o Fin (n+1))
  (he : ∀ i, e i < v) (hd : ∀ i, v < d i)
  (se : ∀ i, i < v → ∃ j, e j = i) (sd : ∀ i, v < i → ∃ j, d j = i)

include he hd se sd in
/-- **The letters of the list at every vertex** are those of the tuple in which the word at the
vertex `v` is replaced by `y`. -/
theorem reads_updated (i : Fin (n+1)) :
    Reads (owners (e ∘ JetWord.owner (x ∘ e)) v (d ∘ JetWord.owner (x ∘ d)) y.len)
      (join (labels (x ∘ e)) y.label (labels (x ∘ d)))
      (join (jets (x ∘ e)) y.jet (jets (x ∘ d))) i (update x v y i) := by
  let A := x ∘ e
  let B := x ∘ d
  rcases lt_trichotomy i v with hi|hi|hi
  · rw [update_of_ne hi.ne]
    obtain ⟨p,rfl⟩ := se _ hi
    refine ⟨Fin.castAdd (y.len+size B) ∘ place A p,fun _ _ h => place_strict A p h,
      ?_,?_,?_,?_⟩
    · simp [owners,join,A,B,owner_place]
    · simp [join,A,B,labels_place]
    · simp [join,A,B,jets_place]
    · intro j
      induction j using Fin.addCases with
      | left j =>
        simp only [owners,join,Fin.append_left,Function.comp_apply,EmbeddingLike.apply_eq_iff_eq]
        intro hj
        obtain ⟨q,rfl⟩ := place_surj (x ∘ e) hj
        exact ⟨q,rfl⟩
      | right j =>
        induction j using Fin.addCases
        · simp [owners,join,hi.ne']
        · simp [owners,join,fun q => (hi.trans (hd q)).ne']
  · subst i
    rw [update_self]
    refine ⟨pos (size A) (size B),fun _ _ h => Nat.add_lt_add_left h _,?_,?_,?_,?_⟩
    · intro j
      exact join_pos _ _ _ j
    · intro j
      exact join_pos _ _ _ j
    · intro j
      exact join_pos _ _ _ j
    · intro j
      induction j using Fin.addCases with
      | left => simp [owners,join,fun q => (he q).ne]
      | right j =>
        induction j using Fin.addCases with
        | left j => exact fun _ => ⟨j,rfl⟩
        | right => simp [owners,join,fun q => (hd q).ne']
  · rw [update_of_ne hi.ne']
    obtain ⟨p,rfl⟩ := sd _ hi
    refine ⟨Fin.natAdd (size A) ∘ Fin.natAdd y.len ∘ place B p,
      fun _ _ h => Nat.add_lt_add_left (Nat.add_lt_add_left (place_strict B p h) _) _,
      ?_,?_,?_,?_⟩
    · simp [owners,join,A,B,owner_place]
    · simp [join,A,B,labels_place]
    · simp [join,A,B,jets_place]
    · intro j
      induction j using Fin.addCases with
      | left => simp [owners,join,fun q => ((he q).trans hi).ne]
      | right j =>
        induction j using Fin.addCases with
        | left => simp [owners,join,hi.ne]
        | right j =>
          simp only [owners,join,Fin.append_right,Function.comp_apply,EmbeddingLike.apply_eq_iff_eq]
          intro hj
          obtain ⟨q,rfl⟩ := place_surj (x ∘ d) hj
          exact ⟨q,rfl⟩

end HTProof.Pairing.Lambda
end

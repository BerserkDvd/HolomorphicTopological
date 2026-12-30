module

public import HTProof.Fields.WordPlaces
public import HTProof.Uniform.Couplings

/-!
# The letters of a tuple of products of words

Layer F, for statement M1 of `SPEC.md`, section 8. The letters of a tuple of products of closed words, one at every
vertex, are listed in the order of the vertices (`JetWord.labels`). The permutation `nextAll x` maps every letter to the
next one of its word. It has as many cycles as there are words (`cycleCount_nextAll`).

If indices are chosen for the letters of every vertex, they are together indices for all letters (`joinIndices`), and
the entries of the matrices at the vertices are the entries for these indices (`labels_entry`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator
open Pairing.Operator.JetWord (labelsOfWords labelsOfWords_place place owner labels jets owner_place labels_place
  place_surj)
open Strings.Lines (Typed)
open scoped Classical

variable {ι A I ν : Type} {q : Types ι A} {H n : ℕ} (x : Fin n → TraceWord q H)

/-- The lists of letters of a tuple of products of words. -/
abbrev lists : Fin n → JetWord ι H := fun v => (x v).toJetWord

/-- **The next letter** of the same word, for all letters of a tuple. -/
def nextAll : Perm (Fin (JetWord.size (lists x))) :=
  ((JetWord.index (lists x)).toEquiv.trans ofLex).symm.permCongr (Equiv.sigmaCongrRight fun v => (x v).next)

theorem nextAll_place (v : Fin n) (j : Fin (x v).len) :
    nextAll x (place (lists x) v j) = place (lists x) v ((x v).next j) := by
  have h : ((JetWord.index (lists x)).toEquiv.trans ofLex) (place (lists x) v j) = ⟨v, j⟩ :=
    congrArg ofLex ((JetWord.index (lists x)).apply_symm_apply (toLex ⟨v, j⟩))
  rw [nextAll, Equiv.permCongr_apply, Equiv.symm_symm, h]
  rfl

theorem place_cases {P : Fin (JetWord.size (lists x)) → Prop} (h : ∀ v j, P (place (lists x) v j))
    (s : Fin (JetWord.size (lists x))) : P s := by
  obtain ⟨j, hj⟩ := place_surj (lists x) (rfl : owner (lists x) s = owner (lists x) s)
  exact hj ▸ h _ j

theorem owner_nextAll (s : Fin (JetWord.size (lists x))) : owner (lists x) (nextAll x s) = owner (lists x) s :=
  place_cases x (P := fun s => owner (lists x) (nextAll x s) = owner (lists x) s)
    (fun v j => by rw [nextAll_place, owner_place, owner_place]) s

/-- Every vertex has a letter. -/
theorem owner_surjective : Function.Surjective (owner (lists x)) := fun v =>
  ⟨place (lists x) v ⟨0, (x v).pos⟩, owner_place _ _ _⟩

theorem closed_nextAll : q.Closed (labels (lists x)) (nextAll x) :=
  place_cases x (P := fun s => q.tgt (labels (lists x) s) = q.src (labels (lists x) (nextAll x s))) fun v j => by
    rw [nextAll_place, labels_place, labels_place]
    exact (x v).closed j

/-- **The number of the words.** -/
theorem cycleCount_nextAll : cycleCount (nextAll x) = ∑ v, (x v).words := by
  refine Nat.pow_right_injective le_rfl ?_
  change 2 ^ _ = 2 ^ _
  rw [← Lines.card_fixed 2 (nextAll x), ← Finset.prod_pow_eq_pow_sum]
  have h (v : Fin n) : 2 ^ (x v).words = Fintype.card {p : Fin (x v).len → Fin 2 // ∀ s, p ((x v).next s) = p s} :=
    (Lines.card_fixed 2 (x v).next).symm
  rw [Finset.prod_congr rfl fun v _ => h v, ← Fintype.card_pi]
  let L := labelsOfWords (β := Fin 2) (lists x)
  refine Fintype.card_congr ((L.symm.subtypeEquiv (q := fun g : ∀ v, Fin (x v).len → Fin 2 =>
    ∀ v s, g v ((x v).next s) = g v s) fun f => ?_).trans
      (Equiv.subtypePiEquivPi (p := fun {v} (g : Fin (x v).len → Fin 2) => ∀ s, g ((x v).next s) = g s)))
  constructor
  · intro h1 v s
    change f (place (lists x) v ((x v).next s)) = f (place (lists x) v s)
    rw [← nextAll_place, h1]
  · intro h1
    exact place_cases x (P := fun s => f (nextAll x s) = f s) fun v s => by
      rw [nextAll_place]
      exact h1 v s

/-! ## Indices -/

variable {τ : I → A}

/-- **Indices for the letters of every vertex** are the same as indices for all letters. -/
def joinIndices : (∀ v, Typed τ (q.src ∘ (x v).label)) ≃ Typed τ (q.src ∘ labels (lists x)) where
  toFun r := ⟨labelsOfWords (lists x) fun v => (r v).1,
    place_cases x (P := fun s => τ (labelsOfWords (lists x) (fun v => (r v).1) s) = q.src (labels (lists x) s))
      fun v j => by
        rw [labelsOfWords_place, labels_place]
        exact (r v).2 j⟩
  invFun r v := ⟨r.1 ∘ place (lists x) v, fun j =>
    (r.2 (place (lists x) v j)).trans (congrArg q.src (labels_place (lists x) v j))⟩
  left_inv r := funext fun v => Subtype.ext (funext fun j => labelsOfWords_place (lists x) (fun v => (r v).1) v j)
  right_inv r := Subtype.ext ((labelsOfWords (lists x)).apply_symm_apply r.1)

theorem joinIndices_place (r : ∀ v, Typed τ (q.src ∘ (x v).label)) (v : Fin n) (j : Fin (x v).len) :
    (joinIndices x r).1 (place (lists x) v j) = (r v).1 j := labelsOfWords_place (lists x) (fun v => (r v).1) v j

variable {odd : ι → Bool} {o : ν → Bool} (e : Names q τ odd o)

/-- **The entries at the vertices** are those for the indices of all letters. -/
theorem labels_entry (r : ∀ v, Typed τ (q.src ∘ (x v).label)) :
    labels (fun v => (x v).entry e (r v)) = e.name ∘ entries (closed_nextAll x) (joinIndices x r) := by
  funext s
  refine place_cases x (P := fun s => labels (fun v => (x v).entry e (r v)) s =
    e.name (entries (closed_nextAll x) (joinIndices x r) s)) (fun v j => ?_) s
  refine (labels_place (fun v => (x v).entry e (r v)) v j).trans (congrArg e.name (Subtype.ext ?_))
  change ((x v).label j, (r v).1 j, (r v).1 ((x v).next j)) = (labels (lists x) (place (lists x) v j),
    (joinIndices x r).1 (place (lists x) v j), (joinIndices x r).1 (nextAll x (place (lists x) v j)))
  rw [nextAll_place, labels_place, joinIndices_place, joinIndices_place]

end HTProof.Uniform
end

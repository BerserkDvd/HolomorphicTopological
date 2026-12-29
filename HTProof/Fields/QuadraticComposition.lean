module

public import HTProof.Fields.EdgeJets
public import HTProof.Fields.QuadraticJets

/-!
# The quadratic identities for all derivatives of the letters

Layer F, for statement D1 of `SPEC.md`, section 5. The statement of `QuadraticJets.lean` is extended
to arbitrary polynomials in the derivatives of all letters, paired and unpaired. A derivative of a
paired letter is a derivative in the shift of its edge, with a minus sign at the second end. For a
set `B` of vertices the letters are contracted first along the edges with both ends in `B` and then
along the other edges (`composeEdges`, `compose`).

`quadratic_composition`: the sum of the two successive contractions over all sets `B` for which both
graphs are Laman graphs, with the signs of the quadratic identities U7, is a sum of total
derivatives.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n m H T : ℕ} {ι : Type} [Fintype ι]

/-- The contraction along a graph is additive. -/
theorem applyI_add {N M : ℕ} (F : Graph N M) (T : ℕ) (r : ι → Fin N)
    (P Q : Jets (Letter M ι) H) :
    applyI F T r (P + Q) = applyI F T r P + applyI F T r Q := by
  cases N <;> cases M <;> simp only [applyI, add_zero]
  split <;> simp

/-- The contraction along a graph on a part of the vertices is additive. -/
theorem onBlock_add {N M : ℕ} (F : Graph N M) (T : ℕ) (u : Fin N ↪ Fin n) (r : ι → Fin n)
    (P Q : Jets (Letter M ι) H) :
    onBlock F T u r (P + Q) = onBlock F T u r P + onBlock F T u r Q := by
  cases N <;> simp [onBlock, applyI_add]

variable (r : ι → Fin (n+1)) (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

/-- **The two successive contractions**, first along the edges with both ends in `C` and then along
the other edges, for a polynomial in the shifts of the edges and the derivatives of the unpaired
letters. -/
noncomputable def composeEdges (T : ℕ) (P : EdgeJets (m+1) ι H) : Jets ι H :=
  applyI (G.contract C) T (collapse C ∘ r)
    (onBlock (G.induced C) T (C.orderEmbOfFin rfl).toEmbedding (remainingOwner r G C)
      (splitJets G C ι H P))

/-- The two successive contractions are additive. -/
theorem composeEdges_add (T : ℕ) (P Q : EdgeJets (m+1) ι H) :
    composeEdges r G C T (P + Q) = composeEdges r G C T P + composeEdges r G C T Q := by
  rw [composeEdges, map_add, onBlock_add, applyI_add]
  rfl

/-- The quadratic identities for polynomials in the shifts of the edges and the derivatives of the
unpaired letters. -/
theorem quadratic_edges (hd : 0 < H + T) (P : EdgeJets (m+1) ι H) :
    (∑ B, if pairBlock G B H T then
      G.insertionSign B (H+T) • composeEdges r G B T P else 0) ∈ totals ι H := by
  induction P using wordJet_induction with
  | word q P =>
    simp only [composeEdges, splitJets_wordJet]
    exact quadratic_jets G r hd q P
  | add P Q hP hQ =>
    convert (totals ι H).add_mem hP hQ using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    split <;> simp [composeEdges_add]

/-- **The two successive contractions** for a polynomial in the derivatives of all letters. For a
graph without edges it is zero. -/
noncomputable def compose {M : ℕ} (F : Graph (n+1) M) (T : ℕ)
    (P : Jets (Letter M ι) H) : Jets ι H :=
  match M, F, P with
  | 0, _, _ => 0
  | _ + 1, F, P => composeEdges r F C T (differences _ _ _ P)

/-- **The quadratic identities for arbitrary polynomials in the derivatives of all letters.** The
sum over the sets `B` for which both graphs are Laman graphs, with the signs of U7, is a sum of
total derivatives. -/
theorem quadratic_composition (F : Graph (n+1) m) (hd : 0 < H + T)
    (P : Jets (Letter m ι) H) :
    (∑ B, if accepts F B H T (fun _ Q => Q.Laman H T) then
      F.insertionSign B (H+T) • compose r B F T P else 0) ∈ totals ι H := by
  cases m with
  | zero => simp [compose]
  | succ m => exact quadratic_edges r F hd (differences _ _ _ P)

end HTProof.Pairing

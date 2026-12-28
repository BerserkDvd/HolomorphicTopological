module

public import HTProof.Fields.EdgeJets

/-!
# Quadratic cancellation for arbitrary derivatives

Statement D1 at fixed pairing, for an arbitrary polynomial in all the
derivatives of the original letters. Both contractions act on their
own letters, with target derivatives carrying the sign from the edge
difference. The result is valid for any parent graph.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

variable {n m H T : ℕ} {ι : Type} [Fintype ι]

theorem applyI_add {N M : ℕ} (F : Graph N M) (T : ℕ) (r : ι → Fin N)
    (P Q : Jets (Letter M ι) H) :
    applyI F T r (P + Q) = applyI F T r P + applyI F T r Q := by
  cases N <;> cases M <;> simp only [applyI, add_zero]
  split <;> simp

theorem onBlock_add {N M : ℕ} (F : Graph N M) (T : ℕ) (u : Fin N ↪ Fin n) (r : ι → Fin n)
    (P Q : Jets (Letter M ι) H) :
    onBlock F T u r (P + Q) = onBlock F T u r P + onBlock F T u r Q := by
  cases N <;> simp [onBlock, applyI_add]

variable (r : ι → Fin (n+1)) (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

noncomputable def composeEdges (T : ℕ) (P : EdgeJets (m+1) ι H) : Jets ι H :=
  applyI (G.contract C) T (collapse C ∘ r)
    (onBlock (G.induced C) T (C.orderEmbOfFin rfl).toEmbedding (remainingOwner r G C)
      (splitJets G C ι H P))

theorem composeEdges_add (T : ℕ) (P Q : EdgeJets (m+1) ι H) :
    composeEdges r G C T (P + Q) = composeEdges r G C T P + composeEdges r G C T Q := by
  rw [composeEdges, map_add, onBlock_add, applyI_add]
  rfl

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

/-- The twice contracted jet attached to a pairing and a block. -/
noncomputable def compose {M : ℕ} (F : Graph (n+1) M) (T : ℕ)
    (P : Jets (Letter M ι) H) : Jets ι H :=
  match M, F, P with
  | 0, _, _ => 0
  | _ + 1, F, P => composeEdges r F C T (differences _ _ _ P)

theorem quadratic_composition (F : Graph (n+1) m) (hd : 0 < H + T)
    (P : Jets (Letter m ι) H) :
    (∑ B, if accepts F B H T (fun _ Q => Q.Laman H T) then
      F.insertionSign B (H+T) • compose r B F T P else 0) ∈ totals ι H := by
  cases m with
  | zero => simp [compose]
  | succ m => exact quadratic_edges r F hd (differences _ _ _ P)

end HTProof.Pairing

module

public import HTProof.Fields.IntrinsicPermutationFlux
public import HTProof.Fields.IntrinsicLetterExchange

/-!
# The signs of the boundary terms are compatible with permutations of the edges

Layer F, for statement D8 of `SPEC.md`, section 7. Let a connected graph with bulk and defect
vertices have the sign `sign`. If its edges are renumbered, the limit of its boundary terms at small
scales, times this sign, changes by the sign `suspendedOrder` of the renumbering (`oriented_local`).
For `faceOrientation` this is the property `EdgeCovariant` (`face_covariant`).

If two neighbouring letters at a vertex are exchanged, the edges of a matching are renumbered, and
the sign `suspendedOrder` occurs also in the change of the Wick factor. The two signs compensate
each other. So the contribution of a matching with a connected graph and a remaining letter changes
only by the Koszul sign of the two letters. This is the condition `GraphExchange` (`face_exchange`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator Graph Graph.Defect Graph.Defect.Intrinsic Koszul
set_option maxHeartbeats 130000
variable {n m k h t r s : ℕ}

variable (D : Finset (Fin n)) (B : Graph n m) (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m))
  (he : ∀ i, e i ∈ J' ↔ i ∈ E) (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)

variable {ι κ : Type} (b : Probe n h t r s)

private theorem ofFn_get_apply {α β : Type} (F : ∀ {j : ℕ}, (Fin j → α) → β) (q : Fin k → α) :
    F (List.ofFn q).get = F q := by
  let g : (Σ j : ℕ, Fin j → α) → β := fun v => F v.2
  exact congrArg g (List.equivSigmaTuple.apply_symm_apply (⟨k,q⟩ : Σ j, Fin j → α))

/-- The limit `localValue` does not change if the derivatives in the shifts are written as a
list. -/
theorem local_ofFn (q : Fin k → Fin m × Fin (h+r)) :
    localValue D B E (List.ofFn q).get b = localValue D B E q b :=
  ofFn_get_apply (fun u => localValue D B E u b) q

include he in
/-- **The limit of the boundary terms with the sign of the graph** after a renumbering `e` of the
edges. It changes by the sign `suspendedOrder`. The graph is connected and has vertices of both
kinds. The set `J'` contains the defect edges after the renumbering. -/
theorem oriented_local (hc : 0 < r+s) (hg : B.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (ha : E ⊆ B.edgeSet D) (face : ℕ) (q : List (Fin m × Fin (h+r))) :
    (suspendedOrder E e h t r s * sign D J' face h t r s) *
      localValue D (B.permEdges e.symm) J' (List.ofFn (Prod.map e id ∘ q.get)).get b =
    sign D E face h t r s * localValue D B E q.get b := by
  have hj : J'ᶜ.card = Eᶜ.card := by
    rw [← Finset.card_map (f := e.toEmbedding) (s := Eᶜ)]
    congr 1
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [he]
  have hh : bulkPhase D J' h t r s = bulkPhase D E h t r s := by simp only [bulkPhase,hj]
  have hi : countPhase D J' face h t r s = countPhase D E face h t r s := by
    simp only [countPhase,hj]
  have ht := local_move D B E J' e he (Prod.map e id ∘ q.get) b hc hg hd hu ha
  have hq : Prod.map e.symm id ∘ (Prod.map e id ∘ q.get) = q.get := by
    funext i
    apply Prod.ext <;> simp
  rw [hq] at ht
  rw [local_ofFn,sign,sign,hh,hi]
  linear_combination (bulkPhase D E h t r s * countPhase D E face h t r s) * ht

/-- The signs `sign` are compatible with permutations of the edges, that is, they have the property
`EdgeCovariant`. -/
theorem sign_covariant (hc : 0 < r+s) (face : ℕ) :
    EdgeCovariant (fun D _ E => sign D E face h t r s) h t r s n := by
  intro D hd hu m m' B E F J' e hg ha h₁ h₂ he
  have hm : m = m' := by simpa using Fintype.card_congr e
  subst m'
  have hf : F = B.permEdges e.symm := by
    have hs : F.src = B.src ∘ e.symm := funext fun i => by simpa using h₁ (e.symm i)
    have ht : F.tgt = B.tgt ∘ e.symm := funext fun i => by simpa using h₂ (e.symm i)
    cases F
    simp only at hs ht
    subst_vars
    rfl
  subst F
  intro q b
  simpa only [reflectWord,reflect,Finset.notMem_empty,↓reduceIte,Finset.prod_const_one,mul_one]
    using oriented_local D B E J' e he b hc hg hd hu ha face q

/-- The signs `faceOrientation` of the boundary terms are compatible with permutations of the
edges. -/
theorem face_covariant (hc : 0 < r+s) :
    EdgeCovariant (faceOrientation h t r s) h t r s n :=
  sign_covariant hc 1

/-- **The exchange of two neighbouring letters at a vertex** changes the contributions of the
matchings, with the signs `faceOrientation`, by the Koszul sign of the two letters. -/
theorem face_exchange (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (hd : 0 < h+t) (hc : 0 < r+s) :
    GraphExchange G A (faceOrientation h t r s) n :=
  graph_exchange G A _ hd (face_covariant hc)

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

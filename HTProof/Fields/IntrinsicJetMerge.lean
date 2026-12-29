module

public import HTProof.Fields.IntrinsicJetTransfer

/-!
# The contraction of the inner matching

Layer F, for statement D8 of `SPEC.md`, section 7. A set `B` of vertices divides the letters of a
graph into the letters of the pairs in `B`, the letters of the other pairs, and the remaining
letters.

* `exterior_cast`: the integral of a graph does not change if the numbers `m` of its edges and `k`
  of the remaining letters are replaced by equal numbers `m'` and `k'`.
* `cut_merge` is the formula `cut_evaluation` of `IntrinsicJetTransfer.lean` for polynomials in
  which the three groups of letters are numbered separately.
* `first` is the contraction of the pairs of an inner matching `x`, that is, a matching of letters
  at the vertices in `B`, as a map on the polynomials in the derivatives of all letters. It is
  computed from `x` alone, with the graph and the defect edges of `x`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

open Graph.Defect.Intrinsic (innerSpecies outerSpecies)
variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (E : Finset (Fin m)) (L : ℝ)

/-- The integral of a graph does not change if the numbers `m` of the edges and `k` of the remaining
letters are replaced by equal numbers `m'` and `k'`. -/
theorem exterior_cast {m' k' : ℕ} (b : Fin k' → ι) (τ : Fin k' → Fin (n+1))
    (F : Graph (n+1) m') (E' : Finset (Fin m')) (e : m = m') (f : k = k')
    (he : ∀ i, Fin.cast e i ∈ E' ↔ i ∈ E)
    (hs : ∀ i, F.src (Fin.cast e i) = A.src i)
    (ht : ∀ i, F.tgt (Fin.cast e i) = A.tgt i)
    (hb : ∀ i, b (Fin.cast f i) = a i) (hτ : ∀ i, τ (Fin.cast f i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b τ D F E' L (rename (Prod.map (along e (Fin.cast f)) id) U) =
      exteriorValue φ a ρ D A E L U := by
  subst k' m'
  have hF : F = A := by
    cases F
    cases A
    congr <;> exact funext (by assumption)
  have h₁ : b = a := funext hb
  have h₂ : τ = ρ := funext hτ
  have hE : E' = E := Finset.ext he
  subst E' F b τ
  have hi : Prod.map (along (rfl : m = m) (Fin.cast (rfl : k = k)))
      (id : Fin (h+r) → Fin (h+r)) = id := by
    funext ⟨i,j⟩
    rcases i with i|i|i <;> rfl
  rw [hi,rename_id]
  rfl

variable (hd : D.Nonempty) (B : Finset (Fin (n+1))) (hc : 0 < r+s)
  (hn : B.Nonempty) (hp : B ≠ Finset.univ) (hdim : 0 < h+t) {L : ℝ} (hL : 0 < L)

include hn hp hdim hL hd in
/-- The contribution of the set `B`, for a polynomial `Q` in the derivatives of the letters of the
pairs in `B`, of the letters of the other pairs and of the remaining letters. -/
theorem cut_merge (he : E ⊆ A.edgeSet D) (b : R) (hg : A.Connected)
    (hm : 0 < m) (hk : 0 < k) (Q : Jets (Both A B (Fin k)) (h+r)) :
    jetMap φ D B A E he hc L a ρ
      (differences _ _ _ (rename (Prod.map (mergeSlots A B) id) Q)) b =
      exteriorValue φ a (Graph.collapse B ∘ ρ) (outerMarks D B) (A.contract B) (outerSpecies A E B) L
        (insert (innerMarks D B) (A.induced B) (innerSpecies A E B) (B.orderEmbOfFin rfl).toEmbedding
          (middleOwner A B ρ) t hc Q) ⊗ₜ[ℂ] b := by
  cases m with
  | zero => omega
  | succ m =>
    have hstage : Prod.map (mergeSlots A B) (id : Fin (h+r) → Fin (h+r)) =
        (stageEquiv A B (Fin k) (h+r)).symm := by
      funext ⟨i,j⟩
      rcases i with i|i|i|i|i <;> rfl
    rw [cut_evaluation φ a ρ D b hk hd A E he B hg hn hp hdim hc hL,hstage,rename_rename,
      Equiv.self_comp_symm,rename_id]
    rfl

variable {l : ℕ} {w : Fin l → Fin (n+1)} (x : Inside w B) (y : Next B x.val)
  {κ : Type} (z : Fin l → ι ⊕ κ)

/-- **The contraction of the inner matching `x`** for the set `B` of vertices: a polynomial `P` in
the derivatives of all letters is mapped to a polynomial in the derivatives of the letters which `x`
leaves. `z` gives the labels of the letters. -/
def first (t : ℕ) (hc : 0 < r+s) (P : Jets (Fin l) (h+r)) :=
  insert (innerMarks D B) (insideGraph B x) (colors D w z x.val) (B.orderEmbOfFin rfl).toEmbedding
    (freeOwner x.val) t hc (arrange x.val P)

end HTProof.Pairing.Defect.Intrinsic.Transfer
end

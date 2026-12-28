module

public import HTProof.Fields.DefectTransport

/-!
# Evaluation on the surviving letters

Section 7, F1. For a joined matching, the interior operator can be
applied to the first matching before the exterior pairs are chosen.
All slots of the second matching retain their original order.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι)
  (ρ : Fin k → Fin (n+1)) (D : Finset (Fin (n+1))) (A : Graph (n+1) m) (L : Λ)

theorem exterior_cast {m' k' : ℕ} (b : Fin k' → ι) (τ : Fin k' → Fin (n+1))
    (F : Graph (n+1) m') (e : m = m') (f : k = k')
    (hs : ∀ i, F.src (Fin.cast e i) = A.src i)
    (ht : ∀ i, F.tgt (Fin.cast e i) = A.tgt i)
    (hb : ∀ i, b (Fin.cast f i) = a i) (hτ : ∀ i, τ (Fin.cast f i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b τ D F L (rename (Prod.map (along e (Fin.cast f)) id) U) =
      exteriorValue φ a ρ D A L U := by
  subst k' m'
  have he : F = A := by
    cases F
    cases A
    congr <;> exact funext (by assumption)
  have h₁ : b = a := funext hb
  have h₂ : τ = ρ := funext hτ
  subst F b τ
  have hi : Prod.map (along (rfl : m = m) (Fin.cast (rfl : k = k)))
      (id : Fin (h+r) → Fin (h+r)) = id := by
    funext ⟨i,j⟩
    rcases i with i|i|i <;> rfl
  rw [hi,rename_id]
  rfl

open Pairing.Defect

variable (hd : D.Nonempty) (B : Finset (Fin (n+1))) (hc : 0 < r+s)
  (hn : B.Nonempty) (hp : B ≠ Finset.univ) {L : Λ} (hL : 0 < L)

include hn hp hL in
theorem cut_merge (b : R) (hg : A.Connected) (hi : (A.induced B).Connected)
    (hm : 0 < m) (hk : 0 < k) (Q : Jets (Both A B (Fin k)) (h+r)) :
    Series.eval (Oriented.atCut B hc L)
      (polynomial φ D hd a ρ b A hg hk
        (differences _ _ _ (rename (Prod.map (mergeSlots A B) id) Q))) =
      insertionOrientation D A B h t r s •
        (exteriorValue φ a (collapse B ∘ ρ) (outerMarks D B) (A.contract B) L
          (insert (innerMarks D B) (A.induced B) (B.orderEmbOfFin rfl).toEmbedding
            (middleOwner A B ρ) t hc Q) ⊗ₜ[ℂ] b) := by
  cases m with
  | zero => omega
  | succ m =>
    have he : Prod.map (mergeSlots A B) (id : Fin (h+r) → Fin (h+r)) =
        (stageEquiv A B (Fin k) (h+r)).symm := by
      funext ⟨i,j⟩
      rcases i with i|i|i|i|i <;> rfl
    rw [cut_evaluation φ a ρ D b hk hd A B hg hn hi hp hc hL,he,rename_rename,
      Equiv.self_comp_symm,rename_id]
    rfl

variable {l : ℕ} {w : Fin l → Fin (n+1)} (x : Inside w B) (y : Next B x.val)

def first (t : ℕ) (hc : 0 < r+s) (P : Jets (Fin l) (h+r)) :=
  insert (innerMarks D B) (insideGraph B x) (B.orderEmbOfFin rfl).toEmbedding
    (freeOwner x.val) t hc (arrange x.val P)

include hp hL in
theorem cut_joined (b : R) (z : Fin l → ι) (P : Jets (Fin l) (h+r))
    (hx : x.val.val.Nonempty) (ha : active B (graph (joined B x y)))
    (hk : 0 < (unused (joined B x y)).card) :
    Series.eval (Oriented.atCut B hc L)
      (polynomial φ D hd (z ∘ freeLabel (joined B x y)) (freeOwner (joined B x y)) b
        (graph (joined B x y)) ha.1 hk (differences _ _ _ (arrange (joined B x y) P))) =
    insertionOrientation D (graph (joined B x y)) B h t r s •
      (exteriorValue φ (z ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (outerMarks D B)
        (graph y) L (arrange y (first D B x t hc P)) ⊗ₜ[ℂ] b) := by
  have hm : 0 < (joined B x y).val.card :=
    Finset.card_pos.mpr (hx.mono Finset.subset_union_left)
  obtain ⟨e,he⟩ := hx
  have hn : B.Nonempty := ⟨_,(x.prop e he).1⟩
  rw [arrange_both,cut_merge φ _ _ D _ hd B hc hn hp hL b ha.1 ha.2.2 hm hk,
    insert_along _ _ hc _ _ _ _ _ _ (first_src B x y) (first_tgt B x y) (viaSecond_owner B x y)]
  have H := exterior_cast φ (z ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (outerMarks D B)
    (graph y) L (z ∘ freeLabel (joined B x y)) (collapse B ∘ freeOwner (joined B x y))
    ((graph (joined B x y)).contract B) (outer_count B x y) (final_count B x y)
    (next_src B x y) (next_tgt B x y) (fun i => congrArg z (final_label B x y i))
    (final_owner B x y) (arrange y (first D B x t hc P))
  have he : along (outer_count B x y) (Fin.cast (final_count B x y)) ∘ places y = viaSecond B x y :=
    funext fun i => (viaSecond_apply B x y i).symm
  conv_lhs at H => rw [arrange,rename_rename,Prod.map_comp_map,he,Function.id_comp]
  rw [← H]
  rfl

end HTProof.Pairing.Marked
end

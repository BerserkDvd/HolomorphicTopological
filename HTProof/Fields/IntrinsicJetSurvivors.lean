module

public import HTProof.Fields.IntrinsicInherited
public import HTProof.Fields.IntrinsicJetMerge

/-!
# The outer matching after the contraction of the inner matching

Layer F, for statement D8 of `SPEC.md`, section 7. Let a matching be composed of an inner matching
`x` of letters at the vertices in a set `B` and an outer matching `y` of the letters which `x`
leaves. The fields of the defect are at vertices on the defect (`Confined`). `cut_joined`: the
contribution of `B` for the graph of the whole matching is the integral of the graph of `y`, for the
polynomial `first D B x z t hc P` in the derivatives of the letters which `x` leaves. This
polynomial does not depend on `y`. So the sum over the outer matchings can be taken for a fixed
inner matching.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

open Graph.Defect.Intrinsic (innerSpecies outerSpecies)
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι ⊕ κ → Bool} (φ : TestField odd (h+r) (t+s) σ J)
  (D B : Finset (Fin (n+1))) (hc : 0 < r+s)
  {l : ℕ} {w : Fin l → Fin (n+1)} (x : Inside w B) (y : Next B x.val)
  (z : Fin l → ι ⊕ κ) (hd : D.Nonempty) (hp : B ≠ Finset.univ) (hdim : 0 < h+t)
  {L : ℝ} (hL : 0 < L) (hz : Confined D w z)

include hd hp hdim hL hz in
/-- **The contribution of the set `B` for the matching composed of `x` and `y`** is the integral of
the graph of the outer matching `y`, applied to the contraction of the inner matching `x`. The
labels, the vertices and the defect edges of `y` are those of the letters which `x` leaves. -/
theorem cut_joined (b : R) (P : Jets (Fin l) (h+r))
    (hx : x.val.val.Nonempty) (ha : active B (graph (joined B x y)))
    (hk : 0 < (unused (joined B x y)).card) :
    jetMap φ D B (graph (joined B x y)) (colors D w z (joined B x y)) (allowed D _ z _) hc L
        (z ∘ freeLabel (joined B x y)) (freeOwner (joined B x y))
        (differences _ _ _ (arrange (joined B x y) P)) b =
      exteriorValue φ (z ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (outerMarks D B)
        (graph y) (colors (outerMarks D B) (Graph.collapse B ∘ freeOwner x.val)
          (z ∘ freeLabel x.val) y) L (arrange y (first D B x z t hc P)) ⊗ₜ[ℂ] b := by
  have hm : 0 < (joined B x y).val.card :=
    Finset.card_pos.mpr (hx.mono Finset.subset_union_left)
  obtain ⟨e,he⟩ := hx
  have hn : B.Nonempty := ⟨_,(x.prop e he).1⟩
  rw [arrange_both,cut_merge φ _ _ D _ _ hd B hc hn hp hdim hL _ b ha.1 hm hk,
    insert_along (innerMarks D B) (insideGraph B x) (colors D w z x.val) hc
      _ _ _ _ _ _ _ (first_color D B z x y) (first_src B x y) (first_tgt B x y) (viaSecond_owner B x y)]
  have H := exterior_cast φ (z ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (outerMarks D B)
    (graph y) (colors (outerMarks D B) (Graph.collapse B ∘ freeOwner x.val)
      (z ∘ freeLabel x.val) y) L (z ∘ freeLabel (joined B x y))
    (Graph.collapse B ∘ freeOwner (joined B x y))
    ((graph (joined B x y)).contract B)
    (outerSpecies (graph (joined B x y)) (colors D w z (joined B x y)) B)
    (outer_count B x y) (final_count B x y) (next_color D B z x y hz)
    (next_src B x y) (next_tgt B x y) (fun i => congrArg z (final_label B x y i))
    (final_owner B x y) (arrange y (first D B x z t hc P))
  have he : along (outer_count B x y) (Fin.cast (final_count B x y)) ∘ places y = viaSecond B x y :=
    funext fun i => (viaSecond_apply B x y i).symm
  conv_lhs at H => rw [arrange,rename_rename,Prod.map_comp_map,he,Function.id_comp]
  rw [← H]
  rfl

end HTProof.Pairing.Defect.Intrinsic.Transfer
end

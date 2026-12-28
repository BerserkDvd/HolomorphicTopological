module

public import HTProof.Fields.ProperEvaluation
public import HTProof.Fields.SurvivorComposition

/-!
# The exterior amplitude on the surviving word

Layer F, for F1 and D3. Contract the inner matching first.
Then pack the exterior pairs on the surviving word, keeping
the inherited order of both the exterior edges and the final
letters. No momentum conservation is imposed on the test.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open Graph MvPolynomial

variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} {H T n m k l : ℕ} (φ : TestField odd H T σ J)
  (L : ℝ) (B : Finset (Fin (n+1)))

theorem afterCollision_merge (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
    (F : Graph (n+1) m) (hm : 0 < m) (Q : Jets (Both F B (Fin k)) H) :
    φ.afterCollision a ρ F B L (rename (Prod.map (mergeSlots F B) id) Q) =
      φ.exteriorValue a (collapse B ∘ ρ) (F.contract B) L
        (onBlock (F.induced B) T (B.orderEmbOfFin rfl).toEmbedding (middleOwner F B ρ) Q) := by
  cases m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m =>
    have he : Prod.map (mergeSlots F B) (id : Fin H → Fin H) =
        (stageEquiv F B (Fin k) H).symm := by
      funext ⟨i,j⟩
      rcases i with i|i|i|i|i <;> rfl
    change φ.evaluateEdges a _ _ L (outerJets F B ρ T
      (rename (stageEquiv F B _ _) (rename (Prod.map (mergeSlots F B) id) Q))) = _
    rw [he,rename_rename,Equiv.self_comp_symm,rename_id]
    rfl

variable {w : Fin l → Fin (n+1)} (x : Inside w B) (y : Next B x.val)

theorem afterCollision_joined (hx : x.val.val.Nonempty) (a : Fin l → ι) (P : Jets (Fin l) H) :
    φ.afterCollision (a ∘ freeLabel (joined B x y)) (freeOwner (joined B x y))
      (graph (joined B x y)) B L (arrange (joined B x y) P) =
    φ.exteriorValue (a ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (graph y) L
      (arrange y (firstJet B x T P)) := by
  have hm : 0 < (joined B x y).val.card :=
    Finset.card_pos.mpr (hx.mono Finset.subset_union_left)
  rw [arrange_both,afterCollision_merge _ _ _ _ _ _ hm,
    onBlock_along _ _ _ _ _ _ _ (first_src B x y) (first_tgt B x y) (viaSecond_owner B x y)]
  have h := φ.exterior_cast (a ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (graph y) L
    (a ∘ freeLabel (joined B x y)) (collapse B ∘ freeOwner (joined B x y))
    ((graph (joined B x y)).contract B) (outer_count B x y) (final_count B x y)
    (next_src B x y) (next_tgt B x y) (fun i => congrArg a (final_label B x y i))
    (final_owner B x y) (arrange y (firstJet B x T P))
  have he : along (outer_count B x y) (Fin.cast (final_count B x y)) ∘ places y = viaSecond B x y :=
    funext fun i => (viaSecond_apply B x y i).symm
  conv_lhs at h => rw [arrange,rename_rename,Prod.map_comp_map,he,Function.id_comp]
  exact h

end HTProof.Pairing.TestField
end

module

public import HTProof.Fields.IntrinsicCutTuples
public import HTProof.Fields.IntrinsicSelectedWard

/-!
# The contribution of a set of vertices in terms of the words outside and in the set

Layer F, for statement D8 of `SPEC.md`, section 7. Let the words at all vertices be chosen by `e`,
and let `C` be a proper subset of the vertices.

* `contribution_eq`: the term `selectedBlock` of `C` in the anomaly is `contribution` for the
  restrictions of `e` to the complement of `C` and to `C`.
* `selected_small`: this term is zero if `C` has fewer than two elements, because then no pair of
  letters is in `C`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 170000
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hc : 0 < r+s) (L : ℝ)

open Koszul JetWord Graph LoopPolynomial

/-- **The term of the set `C`** is the contribution of the words outside `C` and in `C`. -/
theorem contribution_eq (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index)
    (hi : C.card = k+1) (ho : 0 < Cᶜ.card) (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) (hL : 0 < L) :
    contribution φ ψ B Y hc L (e ∘ Cᶜ.orderEmbOfFin rfl) (e ∘ C.orderEmbOfFin hi) =
      selectedBlock φ ψ B Y hc L C e := by
  rw [contribution,split_mixed C e hi,selectedBlock]
  split
  · rename_i hm
    rw [isolate G A _ _ _ _ _ _ _ _ C hi hG hA ho hm.1 hd hL (tuple_confined G A B Y e),
      slice,crossing,← Oriented.outer_extended C e hi,Oriented.inner_resize C e hi,
      Oriented.degree_restrict C e hi,exteriorCrossing]
    have hs {j : ℕ} (T : Finset (Fin (n+1))) (ht : T.card = j) :
        ∑ i, charges B Y (e ∘ T.orderEmbOfFin ht) i = ∑ i ∈ T, parities B Y e i :=
      Koszul.sum_restrict (parities B Y e) T ht
    have ht {j : ℕ} (T : Finset (Fin (n+1))) (ht : T.card = j) :
        product B Y (e ∘ T.orderEmbOfFin ht) =
          collect (degree (Sum.elim G.odd A.odd) ∘ words B Y e)
            (parities B Y e) (coefficients B Y e) T :=
      collect_restrict (degree (Sum.elim G.odd A.odd) ∘ words B Y e)
        (parities B Y e) (coefficients B Y e) T ht
    have hw : (fun m => product B Y (e ∘ Cᶜ.orderEmbOfFin rfl) *
        (P.hbar ^ loops (k+1) m * product B Y (e ∘ C.orderEmbOfFin hi))) =
        blockCoeff G A P.hbar (words B Y e) (parities B Y e) (coefficients B Y e) C := by
      funext m
      rw [ht,ht,blockCoeff,hi]
    rw [hs Cᶜ rfl,hs C hi,hw]
    simp only [input,words,Function.comp_assoc]
  · rfl

/-- The term of a set with fewer than two vertices is zero. -/
theorem selected_small (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index)
    (hs : C.card < 2) : selectedBlock φ ψ B Y hc L C e = 0 := by
  rw [selectedBlock]
  split
  · rw [selected]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2.1.1
    have he := i.prop j hj
    exact (hs.not_ge (Finset.one_lt_card.mpr ⟨_,he.1,_,he.2,i.val.prop.separate j hj⟩)).elim
  · rfl

end HTProof.Pairing.Defect.Intrinsic.Volume
end

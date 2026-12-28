module

public import HTProof.Fields.IntrinsicInnerSelection

/-!
# A Laman insertion and a sparse quotient

Section 7, F1 and D3. The first matching has its own Laman test,
independent of the choice of second matching. On its remaining
letters the sparse exterior sum acts on the inserted coefficient.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Graph.Defect.Intrinsic Operator JetWord TensorProduct Koszul
open scoped Classical
variable {n m h t r s k : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (D C : Finset (Fin (n+1))) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R) (L : ℝ)

variable (x : Inside (JetWord.owner z) C)

def innerLaman (t s : ℕ) :=
  Graph.Defect.Intrinsic.Laman (Graph.Defect.innerMarks D C) (insideGraph C x)
    (colors D (JetWord.owner z) (JetWord.labels z) x.val) h t r s

theorem inactive_inside (hn : ¬ innerLaman D C z x t s) :
    exteriorMap D C hc G A φ ℏ z u c L x (innerCoefficient D C G A ℏ z u c x) = 0 := by
  unfold innerCoefficient
  dsimp only
  split
  · rename_i ht
    have hu : ¬ Supported (Graph.Defect.innerMarks D C) (insideGraph C x)
        (colors D (JetWord.owner z) (JetWord.labels z) x.val) h t r s :=
      fun h => hn ⟨ht,h⟩
    have hz : exteriorMap D C hc G A φ ℏ z u c L x = 0 := by
      unfold exteriorMap
      refine Finset.sum_eq_zero fun y _ => ?_
      split
      · have he := first_colored D C (JetWord.labels z) x y
          (fun _ K E => Supported (Graph.Defect.innerMarks D C) K E h t r s)
        rw [outerMap,matchingMap,jetMap_inner_zero _ _ _ _ _ _ _ _ _ _ _
          (mt (Iff.mp (iff_of_eq he)) hu),LinearMap.zero_comp]
      · rfl
    rw [hz,LinearMap.zero_apply]
  · rw [map_zero]

def selected : Response σ R :=
  ∑ i : Inside (JetWord.owner z) C with firstActive C i ∧ innerLaman D C z i t s,
    (∑ y : Next C i.val with ((graph y).Connected ∧ 0 < (unused y).card) ∧ Admissible D C z i y t s,
        outerMap D C hc G A φ ℏ z u c L i y)
      (innerCoefficient D C G A ℏ z u c i)

theorem remaining_selected (ha : Confined D (JetWord.owner z) (JetWord.labels z)) :
    remaining D C hc G A φ ℏ z u c L = selected D C hc G A φ ℏ z u c L := by
  rw [remaining,selected,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← exterior_sparse D C hc G A φ ℏ z u c L i ha]
  by_cases hi : innerLaman D C z i t s
  · simp only [hi,and_true]
  · simp only [hi,and_false,↓reduceIte,inactive_inside _ _ _ _ _ _ _ _ _ _ _ _ hi,ite_self]

end HTProof.Pairing.Defect.Intrinsic
end

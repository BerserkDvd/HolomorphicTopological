module

public import HTProof.Fields.IntrinsicInnerSelection
public import HTProof.Fields.IntrinsicOuterSelection

/-!
# The pairs of matchings which contribute to the anomaly

Layer F, for statement D8 of `SPEC.md`, section 7. For a subset `C` of the vertices the contribution
to the anomaly is a sum over a matching `x` of letters at the vertices in `C` and a matching `y` of
the letters which remain. A pair contributes only if it satisfies two conditions.

* The graph of `x` is tight (`innerLaman`): `τ = 0`, `τ ≥ 0` for every set of vertices which
  contains an edge, and all edges between vertices on the defect are defect edges.
* The graph of `y` satisfies the last two of these conditions (`Admissible`).

Each condition concerns only one of the two matchings. If all fields of the defect are at vertices
on the defect (`Confined`), the sum `selected` over these pairs is the whole contribution of `C`
(`remaining_selected`).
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

/-- The graph of the matching `x` of letters at the vertices in `C` satisfies the counting
conditions of a tight graph. -/
def innerLaman (t s : ℕ) :=
  Graph.Defect.Intrinsic.Laman (Graph.Defect.innerMarks D C) (insideGraph C x)
    (colors D (JetWord.owner z) (JetWord.labels z) x.val) h t r s

/-- A matching of letters at the vertices in `C` whose graph is not tight does not contribute. -/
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

/-- The sum over the matchings `i` of letters at the vertices in `C` with a connected tight graph,
and over the matchings `y` of the letters which remain. The graph of `y` is connected, has `τ ≥ 0`
for every set of vertices which contains an edge, and all its edges between vertices on the defect
are defect edges. At least one letter is left. -/
def selected : Response σ R :=
  ∑ i : Inside (JetWord.owner z) C with firstActive C i ∧ innerLaman D C z i t s,
    (∑ y : Next C i.val with ((graph y).Connected ∧ 0 < (unused y).card) ∧ Admissible D C z i y t s,
        outerMap D C hc G A φ ℏ z u c L i y)
      (innerCoefficient D C G A ℏ z u c i)

/-- **Only these pairs of matchings contribute.** It is assumed that all fields of the defect are at
vertices on the defect. -/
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

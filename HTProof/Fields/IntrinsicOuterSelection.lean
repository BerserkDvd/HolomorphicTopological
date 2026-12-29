module

public import HTProof.Fields.IntrinsicExteriorSupport
public import HTProof.Fields.IntrinsicPurePhase
public import HTProof.Fields.IntrinsicSurvivor

/-!
# The outer matchings which contribute

Layer F, for statement D8 of `SPEC.md`, section 7. Let `x` be an inner matching of letters at the
vertices in a set `C` and `y` an outer matching of the letters which `x` leaves. `exteriorSpecies`
is the set of the defect edges of `y`, for the vertices of the contracted graph. `Admissible` says
that the graph of `y` satisfies the condition `Supported`: all edges between vertices on the defect
are defect edges, and `τ ≥ 0` for every set of vertices which contains an edge.

* `outerMap_zero`, `exterior_sparse`: the other outer matchings contribute zero, if the fields of
  the defect are at vertices on the defect (`Confined`). So the sum over the outer matchings can be
  restricted to the admissible ones.
* `exterior_intrinsic`: if all vertices of the contracted graph are on the defect, all edges of an
  admissible matching are defect edges, and the sign `volumeOrientation` is one.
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

variable (x : Inside (JetWord.owner z) C) (y : Next C x.val)

/-- The set of the defect edges of the outer matching `y`, for the vertices and labels of the
letters which the inner matching `x` leaves. -/
def exteriorSpecies :=
  colors (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val)
    (JetWord.labels z ∘ freeLabel x.val) y

/-- The graph of the outer matching `y` can contribute: every edge between two vertices on the
defect is a defect edge, and `τ ≥ 0` for every set of vertices which contains an edge. -/
def Admissible (t s : ℕ) :=
  Supported (Graph.Defect.outerMarks D C) (graph y) (exteriorSpecies D C z x y) h t r s

variable (ha : Confined D (JetWord.owner z) (JetWord.labels z))

include ha in
/-- An outer matching which is not admissible contributes zero. -/
theorem outerMap_zero (hn : ¬ Admissible D C z x y t s) :
    outerMap D C hc G A φ ℏ z u c L x y = 0 := by
  have he := next_colored D C (JetWord.labels z) x y ha
    (fun _ K E => Supported (Graph.Defect.outerMarks D C) K E h t r s)
  have hz := mt (Iff.mp (iff_of_eq he)) hn
  rw [outerMap,matchingMap]
  rw [jetMap_zero _ _ _ _ _ _ _ _ _ _ _ hz,LinearMap.zero_comp]

include ha in
/-- **The sum over the outer matchings can be restricted to the admissible ones.** -/
theorem exterior_sparse :
    exteriorMap D C hc G A φ ℏ z u c L x =
      ∑ y : Next C x.val with ((graph y).Connected ∧ 0 < (unused y).card) ∧ Admissible D C z x y t s,
        outerMap D C hc G A φ ℏ z u c L x y := by
  rw [exteriorMap,Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Admissible D C z x y t s
  · simp only [hy,and_true]
  · simp only [outerMap_zero D C hc G A φ ℏ z u c L x y ha hy,ite_self]

/-- If all vertices of the contracted graph are on the defect, all edges of an admissible outer
matching are defect edges, and the sign of its graph is one. -/
theorem exterior_intrinsic (hm : Graph.Defect.outerMarks D C = Finset.univ)
    (hy : Admissible D C z x y t s) :
    exteriorSpecies D C z x y = Finset.univ ∧
      sign (Graph.Defect.outerMarks D C) (exteriorSpecies D C z x y) 0 h t r s = 1 := by
  have he : exteriorSpecies D C z x y = Finset.univ := by
    rw [hy.1,hm]
    ext
    simp [Graph.mem_edgeList]
  refine ⟨he,?_⟩
  rw [hm,he,intrinsic_sign (by decide)]

end HTProof.Pairing.Defect.Intrinsic
end

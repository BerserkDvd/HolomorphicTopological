module

public import HTProof.Fields.DefectPhase
public import HTProof.Fields.IntrinsicFactor

/-!
# The sign of an insertion and the Wick factor

Layer F, for statement D8 of `SPEC.md`, section 7. The weight of the graph on a set `C` of vertices
is inserted into the integral of the contracted graph with the sign `insertionOrientation`, which
comes from the order of the forms. This file compares it with the Koszul signs of the letters.

* `volumeCrossing` is the sign for the interchange of the positions of the vertices outside `C` with
  the edges in `C`.
* `edge_orientation`: `insertionOrientation` is the product of `geometricSign`, `volumeCrossing` and
  the signs `wickPhase` of the whole graph, of the graph on `C` and of the contracted graph.
* `joined_factor`: let `x` be the inner matching of the pairs in `C` and `y` the outer matching of
  the other pairs. The sign of the insertion, the Wick factor and the coefficients of the whole
  matching are a product of the parts for `x` and for `y`, up to `volumeCrossing` and the sign
  `exteriorCrossing` of the coefficients. In `IntrinsicOrientedFactor.lean` the sign
  `volumeCrossing` is contained in the signs of the graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Operator Graph.Defect.Intrinsic
open scoped Classical
variable {ι κ : Type} {n m h t r s l : ℕ}
  (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (F : Finset (Fin m))

/-- The sign for the interchange of the positions of the vertices outside `C` with the edges in
`C`. -/
def volumeCrossing (h t r s : ℕ) :=
  interchange (∑ i ∈ Cᶜ, width D h t r s i) (∑ i ∈ B.edgeSet C, suspended F h t r s i)

/-- The sign of an insertion in terms of the Koszul signs for the new order of the vertices and
edges. -/
theorem edge_orientation :
    wickPhase F h t r s * insertionOrientation D B F C h t r s =
      wickPhase (innerSpecies B F C) h t r s * wickPhase (outerSpecies B F C) h t r s *
        volumeCrossing D C B F h t r s * geometricSign D C B F h t r s := by
  rw [wick_orientation,geometricSign,vertex_orientation,← volumeCrossing]
  have hv : volumeCrossing D C B F h t r s * volumeCrossing D C B F h t r s = 1 :=
    interchange_sq _ _
  linear_combination -wickPhase (innerSpecies B F C) h t r s * wickPhase (outerSpecies B F C) h t r s *
    (-1 : ℂ)^Graph.Defect.positionInv D Cᶜ h t r s * wickShuffle B F C h t r s * hv

variable {w : Fin l → Fin (n+1)} (x : Inside w C) (y : Next C x.val)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (a : Fin l → ι ⊕ κ)
  (u : Fin (n+1) → ℕ) {R : Type} [Ring R] [Algebra ℂ R] (c : Fin (n+1) → R)

/-- The sign of the insertion, the Wick factor and the coefficients of a matching which is cut at a
set `C` with `τ = 0`, as a product of the parts for the inner matching `x` and the outer matching
`y`. -/
theorem joined_factor (hw : Monotone w)
    (hp : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (width D h t r s))
    (hr : SuperCommutes u c) (hd : 0 < h+t)
    (ht : Graph.Defect.Intrinsic.tau D (graph (joined C x y))
      (colors D w a (joined C x y)) C h t r s = 0) :
    let p := joined C x y
    let K := graph p
    let E := colors D w a p
    let σ := oddPlaces (Sum.elim G.odd A.odd) a
    let η := pair G A D w a
    (wickPhase E h t r s * insertionOrientation D K E C h t r s * wickFactor σ η p) •
        collect (count σ w) u c Finset.univ =
      (wickPhase (innerSpecies K E C) h t r s * wickPhase (outerSpecies K E C) h t r s *
        volumeCrossing D C K E h t r s *
          (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
            exteriorCrossing C u (rootDegree D C h t r s))) •
        (collect (count σ w) u c Cᶜ * collect (count σ w) u c C) := by
  dsimp only
  rw [edge_orientation,mul_assoc _ (geometricSign _ _ _ _ _ _ _ _),mul_smul,
    factor D C x y _ _ u c _ hw hp hr (rank_degree G A D a _ hd) ht,smul_smul]

end HTProof.Pairing.Defect.Intrinsic
end

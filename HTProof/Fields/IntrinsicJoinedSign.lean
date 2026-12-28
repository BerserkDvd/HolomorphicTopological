module

public import HTProof.Fields.IntrinsicFactor

/-!
# The joined coefficient with the computed cut orientation

Section 7, F1 and D3. Apply the coefficient identity to the actual
colors, pairings and signs. The remaining interchange is between
the spectator volumes and the internal suspended edge degree.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Operator Graph.Defect.Intrinsic
open scoped Classical
variable {ι κ : Type} {n m h t r s l : ℕ}
  (D C : Finset (Fin (n+1))) (B : Graph (n+1) m) (F : Finset (Fin m))

def volumeCrossing (h t r s : ℕ) :=
  interchange (∑ i ∈ Cᶜ, profile D h t r s i) (∑ i ∈ B.edgeSet C, suspended F h t r s i)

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

theorem joined_factor (hw : Monotone w)
    (hp : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (profile D h t r s))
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

module

public import HTProof.Fields.IntrinsicCoefficient

/-!
# The sum over the outer matchings is linear in the inner coefficient

Layer F, for statement D8 of `SPEC.md`, section 7. For a subset `C` of the vertices the contribution
to the anomaly is a sum over a matching `x` of letters at the vertices in `C`, the inner matching,
and a matching `y` of the letters which remain, the outer matching. For a fixed `x` the sum over `y`
is a linear function `exteriorMap` of the coefficient `innerCoefficient` of `x`. This coefficient
contains the sign and the Wick factor of `x`, the power of `ħ` for the loops of its graph and the
product of the coefficients of the words at `C`. It is zero unless `τ = 0` for the graph of `x`. So
the contribution of `C` is the sum of the values of `exteriorMap` at these coefficients
(`remaining`, `joined_remaining`).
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

/-- The sum over the matchings `y` of the letters which remain after the matching `x`, as a linear
function of the coefficient of `x`. The graph of `y` is connected, and at least one letter is
left. -/
def exteriorMap (x : Inside (JetWord.owner z) C) : R →ₗ[ℂ] Response σ R :=
  ∑ y : Next C x.val, if (graph y).Connected ∧ 0 < (unused y).card then
    outerMap D C hc G A φ ℏ z u c L x y else 0

/-- The contribution of the subset `C` of vertices: the sum over the matchings `x` of letters at the
vertices in `C` which have a connected graph with an edge, and over the matchings of the letters
which remain. -/
def remaining : Response σ R :=
  ∑ x : Inside (JetWord.owner z) C, if firstActive C x then
    exteriorMap D C hc G A φ ℏ z u c L x (innerCoefficient D C G A ℏ z u c x)
  else 0

/-- The contribution `joinedBlock` of the subset `C` of vertices is `remaining`. It is assumed that
all fields of the defect are at vertices on the defect. -/
theorem joined_remaining (ha : Confined D (JetWord.owner z) (JetWord.labels z)) :
    joinedBlock D C hc G A φ ℏ z u c L = remaining D C hc G A φ ℏ z u c L := by
  unfold joinedBlock remaining
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rw [exteriorMap,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    split
    · exact joined_apply D C hc G A φ ℏ z u c L ha x y
    · rfl
  · rfl

/-- If the coefficients of all matchings of letters at the vertices in `C` are zero, the
contribution of `C` is zero. -/
theorem remaining_zero
    (hz : ∀ x : Inside (JetWord.owner z) C, firstActive C x →
      innerCoefficient D C G A ℏ z u c x = 0) :
    remaining D C hc G A φ ℏ z u c L = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  split
  · rename_i hx
    rw [hz x hx,map_zero]
  · rfl

end HTProof.Pairing.Defect.Intrinsic
end

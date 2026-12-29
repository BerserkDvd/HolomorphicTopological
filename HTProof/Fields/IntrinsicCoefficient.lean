module

public import HTProof.Fields.IntrinsicInherited

/-!
# The coefficient of the inner matching

Layer F, for statement D8 of `SPEC.md`, section 7. Let `C` be a set of vertices, `x` an inner
matching, that is, a matching of letters at the vertices in `C`, and `y` an outer matching of the
letters which `x` leaves. Their contribution `joinedTerm` to the anomaly is the value of a linear
map `outerMap` at an element `innerCoefficient` of the parameters `R` (`joined_apply`).

* `innerCoefficient` contains the sign and the Wick factor of `x`, the power of the loop parameter
  for its graph and the coefficients of the words at the vertices in `C`. It does not depend on `y`.
* `outerCoefficient` is the multiplication by the same data of `y`, by the sign `exteriorCrossing`
  and by the coefficients of the other words.
* `outerMap` is this multiplication followed by the integral of the contracted graph, with the
  weight of the graph of `x` inserted.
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

/-- **The coefficient of the inner matching `x`**: the sign `faceOrientation` of its graph, its Wick
factor, the power of the loop parameter and the coefficients of the words at the vertices in `C`. It
is zero unless `τ = 0` for the graph of `x`. -/
def innerCoefficient (x : Inside (JetWord.owner z) C) : R :=
  let a := JetWord.labels z
  let w := JetWord.owner z
  let E := colors D w a x.val
  let M := Graph.Defect.innerMarks D C
  if Graph.Defect.Intrinsic.tau M (insideGraph C x) E Finset.univ h t r s = 0 then
    (sign M E 1 h t r s * insideFactor C x (oddPlaces (Sum.elim G.odd A.odd) a)
      (pair G A D w a)) •
      (ℏ ^ loops C.card x.val.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ z) u c C)
  else 0

/-- The multiplication by the factors of the outer matching `y`: the sign `volumeOrientation` of its
graph, its Wick factor, the sign `exteriorCrossing`, the power of the loop parameter and the
coefficients of the words at the vertices outside `C`. -/
def outerCoefficient (x : Inside (JetWord.owner z) C) (y : Next C x.val) : R →ₗ[ℂ] R :=
  let M := Graph.Defect.outerMarks D C
  let a := JetWord.labels z ∘ freeLabel x.val
  let w := Graph.collapse C ∘ freeOwner x.val
  let E := colors M w a y
  (sign M E 0 h t r s *
    wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A M w a) y *
      exteriorCrossing C u (rootDegree D C h t r s)) •
    (LinearMap.mulLeft ℂ (ℏ ^ loops (Cᶜ.card+1) y.val.card)).comp
      (LinearMap.mulLeft ℂ (collect (degree (Sum.elim G.odd A.odd) ∘ z) u c Cᶜ))

/-- The contribution of the matchings `x` and `y` as a linear map of the coefficient of `x`: the
factors of `y`, and then the integral of the contracted graph with the weight of the graph of
`x`. -/
def outerMap (x : Inside (JetWord.owner z) C) (y : Next C x.val) : R →ₗ[ℂ] Response σ R :=
  (matchingMap D C hc G A φ z L (joined C x y)).comp (outerCoefficient D C G A ℏ z u c x y)

variable (ha : Confined D (JetWord.owner z) (JetWord.labels z))
  (x : Inside (JetWord.owner z) C) (y : Next C x.val)

include ha in
/-- The contribution of `x` and `y` is `outerMap` at the coefficient of `x`, if the fields of the
defect are at vertices on the defect. -/
theorem joined_apply :
    joinedTerm D C hc G A φ ℏ z u c L x y =
      outerMap D C hc G A φ ℏ z u c L x y (innerCoefficient D C G A ℏ z u c x) := by
  unfold joinedTerm innerCoefficient
  dsimp only
  rw [first_tightness]
  split
  · rw [outerMap,LinearMap.comp_apply]
    congr 1
    rw [first_colored D C (JetWord.labels z) x y
        (fun _ _ E => sign (Graph.Defect.innerMarks D C) E 1 h t r s),
      next_colored D C (JetWord.labels z) x y ha
        (fun _ _ E => sign (Graph.Defect.outerMarks D C) E 0 h t r s),
      outer_odd,outer_pair D C (JetWord.labels z) x G A ha]
    simp only [outerCoefficient,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,
      LinearMap.mulLeft_apply,smul_smul]
    congr 1
    ring
  · rw [map_zero]

end HTProof.Pairing.Defect.Intrinsic
end

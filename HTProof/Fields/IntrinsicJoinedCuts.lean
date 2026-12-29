module

public import HTProof.Fields.IntrinsicOrientedFactor
public import HTProof.Fields.IntrinsicTermCuts

/-!
# The contribution of a set of vertices with separate signs for the two matchings

Layer F, for statement D8 of `SPEC.md`, section 7. The contribution of a proper subset `C` of the
vertices to the anomaly is a sum over the inner matchings `x` of letters at vertices in `C` and the
outer matchings `y` of the letters which remain. In `nestedCut` of `IntrinsicTermCuts.lean` the
signs are those of the graph of the whole matching.

* `joinedTerm` is the term of `x` and `y` with the signs and the powers of the loop parameter of the
  two graphs, written as in `IntrinsicOrientedFactor.lean`. `joinedBlock` is the sum of these terms.
* `signed_nested`: the two sums are equal.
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

/-- The contribution of the inner matching `x` and the outer matching `y` for the set `C`. It is
zero unless `τ = 0` for `C`. The graph on `C` has the sign `faceOrientation` of its boundary terms,
and the contracted graph the sign `volumeOrientation` of its amplitude. The words are `z`, with the
coefficients `c` of the parities `u`. -/
def joinedTerm (x : Inside (JetWord.owner z) C) (y : Next C x.val) : Response σ R :=
  let p := joined C x y
  let K := graph p
  let E := colors D (JetWord.owner z) (JetWord.labels z) p
  let σ := oddPlaces (Sum.elim G.odd A.odd) (JetWord.labels z)
  let η := pair G A D (JetWord.owner z) (JetWord.labels z)
  let f := degree (Sum.elim G.odd A.odd) ∘ z
  if Graph.Defect.Intrinsic.tau D K E C h t r s = 0 then
    matchingMap D C hc G A φ z L p
      ((sign (Graph.Defect.innerMarks D C) (innerSpecies K E C) 1 h t r s *
        sign (Graph.Defect.outerMarks D C) (outerSpecies K E C) 0 h t r s *
          (insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
            exteriorCrossing C u (rootDegree D C h t r s))) •
        (ℏ ^ loops (Cᶜ.card+1) y.val.card *
          (collect f u c Cᶜ * (ℏ ^ loops C.card x.val.val.card * collect f u c C))))
  else 0

/-- The sum of `joinedTerm` over the inner matchings with at least one pair and a connected graph
and the outer matchings with a connected graph and a remaining letter. -/
def joinedBlock : Response σ R :=
  ∑ x : Inside (JetWord.owner z) C, if firstActive C x then
    ∑ y : Next C x.val, if (graph y).Connected ∧ 0 < (unused y).card then
      joinedTerm D C hc G A φ ℏ z u c L x y else 0 else 0

variable (hd : 0 < h+t) (hp : Profile (degree (Sum.elim G.odd A.odd) ∘ z) u (width D h t r s))
  (hr : SuperCommutes u c) (hh : ∀ a, Commute ℏ a)
include hd hp hr hh

/-- The term of `x` and `y` with the signs of the graph of the whole matching is `joinedTerm`. -/
theorem tight_joined (x : Inside (JetWord.owner z) C) (y : Next C x.val)
    (hx : firstActive C x) (hy : (graph y).Connected) :
    tightTerm D C hc G A φ ℏ z u c L (joined C x y) = joinedTerm D C hc G A φ ℏ z u c L x y := by
  unfold tightTerm joinedTerm
  dsimp only
  split
  · rename_i ht
    have he := oriented_loops D C x y G A (JetWord.labels z) u c ℏ
      (monotone_owner z) (by rw [count_owner]; exact hp) hr hd ht hh hx hy
    dsimp only at he
    rw [count_owner] at he
    rw [he]
  · rfl

/-- **The contribution of the set `C`** with the signs of the whole graphs is the one with the signs
of the two parts. -/
theorem signed_nested :
    nestedCut D C hc G A φ ℏ z u c L = joinedBlock D C hc G A φ ℏ z u c L := by
  unfold nestedCut joinedBlock
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    refine Finset.sum_congr rfl fun y _ => ?_
    split
    · rename_i hy
      exact tight_joined D C hc G A φ ℏ z u c L hd hp hr hh x y hx hy.1
    · rfl
  · rfl

end HTProof.Pairing.Defect.Intrinsic
end

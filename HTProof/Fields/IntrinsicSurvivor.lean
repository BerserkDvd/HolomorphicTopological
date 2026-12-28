module

public import HTProof.Fields.IntrinsicCoefficient

/-!
# The remaining Wick sum is linear in the inner coefficient

Section 7, D3. For fixed words, jets and first matching, sum over
every connected exterior matching before applying the coefficient.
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

def exteriorMap (x : Inside (JetWord.owner z) C) : R →ₗ[ℂ] Response σ R :=
  ∑ y : Next C x.val, if (graph y).Connected ∧ 0 < (unused y).card then
    outerMap D C hc G A φ ℏ z u c L x y else 0

def remaining : Response σ R :=
  ∑ x : Inside (JetWord.owner z) C, if firstActive C x then
    exteriorMap D C hc G A φ ℏ z u c L x (innerCoefficient D C G A ℏ z u c x)
  else 0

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

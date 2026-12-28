module

public import HTProof.Fields.IntrinsicExteriorSupport
public import HTProof.Fields.IntrinsicPurePhase

/-!
# Selection at the second matching

Section 7, D3. Prune the exterior sum using the quotient data
alone. In particular a new confined pair cannot be contracted by
a bulk propagator. On the intrinsic locus the volume sign is one.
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

def exteriorSpecies :=
  colors (Graph.Defect.outerMarks D C) (Graph.collapse C ∘ freeOwner x.val)
    (JetWord.labels z ∘ freeLabel x.val) y

def Admissible (t s : ℕ) :=
  Supported (Graph.Defect.outerMarks D C) (graph y) (exteriorSpecies D C z x y) h t r s

variable (ha : Confined D (JetWord.owner z) (JetWord.labels z))

include ha in
theorem outerMap_zero (hn : ¬ Admissible D C z x y t s) :
    outerMap D C hc G A φ ℏ z u c L x y = 0 := by
  have he := next_colored D C (JetWord.labels z) x y ha
    (fun _ K E => Supported (Graph.Defect.outerMarks D C) K E h t r s)
  have hz := mt (Iff.mp (iff_of_eq he)) hn
  rw [outerMap,matchingMap]
  rw [jetMap_zero _ _ _ _ _ _ _ _ _ _ _ hz,LinearMap.zero_comp]

include ha in
theorem exterior_sparse :
    exteriorMap D C hc G A φ ℏ z u c L x =
      ∑ y : Next C x.val with ((graph y).Connected ∧ 0 < (unused y).card) ∧ Admissible D C z x y t s,
        outerMap D C hc G A φ ℏ z u c L x y := by
  rw [exteriorMap,Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Admissible D C z x y t s
  · simp only [hy,and_true]
  · simp only [outerMap_zero D C hc G A φ ℏ z u c L x y ha hy,ite_self]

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

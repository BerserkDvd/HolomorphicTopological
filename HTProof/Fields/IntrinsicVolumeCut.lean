module

public import HTProof.Fields.IntrinsicJetSurvivors
public import HTProof.Fields.IntrinsicSelected
public import HTProof.Fields.IntrinsicVolumeAmplitude

/-!
# The contributions of proper subsets of vertices in terms of amplitudes

Layer F, for statement D8 of `SPEC.md`, section 7. For a proper subset `C` of the vertices the
contribution to the anomaly is a sum over the matchings `x` of letters at the vertices in `C`. The
polynomial of the graph of `x` acts on the derivatives of the letters which remain (`residualJets`).
The letters which remain at `C` are then at the new vertex of the contracted graph. The sum over the
matchings of all remaining letters is the sum `amplitude` for the contracted graphs
(`residualInput`, `exteriorMap_eq`). It is assumed that all fields of the defect are at vertices on
the defect (`Confined`).

`selected_amplitudes`: the contribution of `C` is the sum over `x` of these amplitudes, with the
coefficient `innerCoefficient` of `x`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 180000
open Graph Graph.Defect.Intrinsic Operator JetWord TensorProduct Koszul
variable {n m h t r s k : ℕ} {ι κ σ R J : Type}
  [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  (D C : Finset (Fin (n+1))) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (z : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R) (L : ℝ)


variable (x : Inside (JetWord.owner z) C)

/-- The polynomial in the derivatives of the letters which remain after the matching `x` of letters
at the vertices in `C`: the derivatives of the paired letters and the polynomial of the graph of `x`
are expressed by derivatives of the remaining letters. -/
def residualJets :=
  Transfer.first D C x (JetWord.labels z) t hc (tensorJets (jets z))

/-- The sum over the matchings of the letters which remain after the matching `x`, for the graphs in
which `C` is contracted to one vertex. The element `b` of `R` is the coefficient of `x`. The product
of the coefficients of the words outside `C` stands in front of `b`, with the sign for moving these
coefficients past the interaction which the inner graph gives. -/
def residualInput (b : R) :=
  exteriorCrossing C u (rootDegree D C h t r s) •
    amplitude G A φ ℏ L (Graph.Defect.outerMarks D C)
      (collect (degree (Sum.elim G.odd A.odd) ∘ z) u c Cᶜ * b)
      (Graph.collapse C ∘ freeOwner x.val) (JetWord.labels z ∘ freeLabel x.val)
      (residualJets (t := t) D C hc z x)

variable (hm : D.Nonempty) (hp : C ≠ Finset.univ)
  (hd : 0 < h+t) (hL : 0 < L) (hz : Confined D (JetWord.owner z) (JetWord.labels z))
include hm hp hd hL hz

/-- The sum over the outer matchings is the sum `amplitude` for the contracted graphs. -/
theorem exteriorMap_eq (hx : firstActive C x) (b : R) :
    exteriorMap D C hc G A φ ℏ z u c L x b = residualInput D C hc G A φ ℏ z u c L x b := by
  rw [exteriorMap,LinearMap.sum_apply,residualInput,amplitude,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [matching_eq]
  split
  · rename_i hy
    have h := Transfer.cut_joined φ D C hc x y (JetWord.labels z) hm hp hd hL hz
      (outerCoefficient D C G A ℏ z u c x y b) (tensorJets (jets z)) hx.1
      ((active_joined C x y).mpr ⟨hx,hy.1⟩) (by rw [← final_count]; exact hy.2)
    rw [outerMap,LinearMap.comp_apply,matchingMap]
    rw [h]
    simp only [outerCoefficient,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      TensorProduct.tmul_smul,mul_comm _ (exteriorCrossing _ _ _),mul_smul,residualJets]
    rfl
  · rw [LinearMap.zero_apply,smul_zero]

/-- **The contribution of a proper subset `C` of vertices** is a sum over the matchings `x` of
letters at the vertices in `C` of amplitudes of the contracted graphs. -/
theorem selected_amplitudes :
    selected D C hc G A φ ℏ z u c L =
      ∑ x : Inside (JetWord.owner z) C, if firstActive C x then
        residualInput D C hc G A φ ℏ z u c L x (innerCoefficient D C G A ℏ z u c x)
        else 0 := by
  rw [← remaining_selected _ _ _ _ _ _ _ _ _ _ _ hz,remaining]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · exact exteriorMap_eq _ _ _ _ _ _ _ _ _ _ _ x hm hp hd hL hz (by assumption) _
  · rfl

end HTProof.Pairing.Defect.Intrinsic.Volume
end

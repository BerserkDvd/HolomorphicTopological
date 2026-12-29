module

public import HTProof.Fields.IntrinsicConnected
public import HTProof.Universal.IntrinsicAllCuts

/-!
# The anomaly as a sum over contracted graphs

Layer F, for statement D8 of `SPEC.md`, section 7: steps for statements D3 and D4. The mixed graphs
are those with vertices in the bulk and on the defect. In the sum `connectedInsertions` over the
mixed graphs `Γ` and the proper subsets `C` of their vertices, each term is written as an integral
for the contracted graph `Γ(C)`. The weight of `Γ[C]` is a polynomial in the momenta of the vertices
in `C`. It acts on the test form and on the shifts of the edges of `Γ(C)`. An edge of `Γ(C)` is a
defect edge if it is one in `Γ`.

* `quotientSum` is the sum of these integrals, over all proper subsets `C`.
* `connected_quotient`: it is equal to `connectedInsertions`.
* `anomaly_contractions`, `anomaly_mc_contractions` and `consistency_contractions_iff` are the
  theorems of `IntrinsicConnected.lean` with this sum.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)
variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (Z : Presentation (theory G.odd A r) P (h+t+1) (mixedVector B Y χ hd hc))
  {L : ℝ} (hL : 0 < L)

/-- The sum over the mixed graphs `Γ` and the proper subsets `C` of their vertices of the weight of
`Γ[C]`, inserted into the integral of the contracted graph `Γ(C)` over the times up to `L`. -/
def quotientSum (hc : 0 < r+s) (L : ℝ) : Response σ R :=
  (expansion φ ψ B Y χ P.bound).contractions hc L

include hd hL in
/-- The sum over the connected subsets of the vertices is the sum over the contracted graphs. -/
theorem connected_quotient :
    connectedInsertions φ ψ B Y χ L = quotientSum φ ψ B Y χ hc L := by
  let X := expansion φ ψ B Y χ P.bound
  exact add_left_cancel ((X.anomaly_localCuts hd hc hL).symm.trans (X.anomaly_allCuts hd hc hL))

include hL in
/-- The anomaly for all couplings, as in `anomaly_comparison`, with the sum over the contracted
graphs. -/
theorem anomaly_contractions :
    anomaly φ ψ B Y χ hG hA hd hc L + insertions φ ψ B Y χ hd hc Z L =
      G.actionVariation φ P g hG (Nat.lt_of_lt_of_le hc (by omega))
          (G.eta (Nat.lt_of_lt_of_le hc (by omega)) hG P g) L +
        (theory G.odd A r).actionVariation (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
          hd (defectMC B Y χ hd hc hA) L + quotientSum φ ψ B Y χ hc L := by
  rw [anomaly_comparison φ ψ B Y χ hG hA hd hc Z hL,connected_quotient φ ψ B Y χ hd hc hL]

include hL in
/-- If the two equations hold, the anomaly is the sum over the contracted graphs minus the
insertions of the mixed part of the vector field into the theory on the defect. -/
theorem anomaly_mc_contractions (he : Equations B Y χ hG hA hd hc) :
    anomaly φ ψ B Y χ hG hA hd hc L =
      quotientSum φ ψ B Y χ hc L - insertions φ ψ B Y χ hd hc Z L := by
  rw [anomaly_mc φ ψ B Y χ hG hA hd hc Z hL he,connected_quotient φ ψ B Y χ hd hc hL]

/-- The anomaly is zero for all test fields and all scales if and only if the two equations hold and
the two sums in `anomaly_mc_contractions` are equal. -/
theorem consistency_contractions_iff :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
      (L : ℝ), 0 < L → anomaly φ ψ B Y χ hG hA hd hc L = 0) ↔
    Equations B Y χ hG hA hd hc ∧
      ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
        (L : ℝ), 0 < L →
          quotientSum φ ψ B Y χ hc L = insertions φ ψ B Y χ hd hc Z L := by
  rw [consistency_iff B Y χ hG hA hd hc Z]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h σ J _ _ _ φ ψ L hL
  · rw [← connected_quotient φ ψ B Y χ hd hc hL,h φ ψ L hL]
  · rw [connected_quotient φ ψ B Y χ hd hc hL,h φ ψ L hL]

end HTProof.Pairing.Defect.Intrinsic
end

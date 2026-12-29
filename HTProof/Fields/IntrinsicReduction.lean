module

public import HTProof.Fields.IntrinsicInsertion
public import HTProof.Fields.IntrinsicVector
public import HTProof.Universal.IntrinsicResidual

/-!
# The anomaly and the variation along the vector field

Layer F, for statement D8 of `SPEC.md`, section 7. The anomaly is a sum over the graphs with bulk
vertices only, with defect vertices only, and with both. By the Ward identity of a theory without a
defect the first two sums are the variation of the action of the bulk theory along `η(g)` and that
of the action of the theory on the defect along its own eta. The third sum is the integral of
`mixedVector` over the defect plus a rest `outer` (`outer_eq`). Here `mixedVector` is the mixed part
of the vector field, the sum over the tight graphs with bulk and defect vertices.

So the anomaly plus `insertions` is the variation of the action of the bulk along `η(g)`, plus the
variation of the action of the theory on the defect along the whole vector field `defectMC`, plus
`outer` (`reduction`). Here `insertions` is the sum over the graphs of the theory on the defect with
at least two vertices, one of which carries `mixedVector`. The signs `χ` of the graphs with both
kinds of vertices are arbitrary.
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

/-- The anomaly of the graphs with both kinds of vertices at the scale `L` minus its limit at small
scales. For a graph without defect edges this is a sum over the proper subsets of its vertices. A
tight graph with defect edges contributes zero, and a graph with defect edges and `τ > 0`
contributes its whole anomaly. -/
def outer (L : ℝ) : Response σ R :=
  (expansion φ ψ B Y χ P.bound).cuts hc L + (expansion φ ψ B Y χ P.bound).residual L

/-- The sum over the graphs of the theory on the defect with at least two vertices, one of which
carries the mixed part of the vector field. The presentation `Z` contains the words of the
latter. -/
def insertions (L : ℝ) : Response σ R :=
  spectators (test G.odd A φ ψ) Y Z L

include hL in
/-- The anomaly of the graphs with both kinds of vertices is the integral of the mixed part of the
vector field over the defect plus `outer`. -/
theorem outer_eq :
    (expansion φ ψ B Y χ P.bound).anomaly L =
      (integral G.odd A φ ψ).rTensor R (mixedVector B Y χ hd hc).val +
        outer φ ψ B Y χ hc L := by
  rw [Graph.Defect.Intrinsic.Series.reduction _ hc hL,add_assoc]
  exact congrArg (· + outer φ ψ B Y χ hc L) (obstruction_eta φ ψ B Y χ hc)

include hL

/-- **The anomaly for any couplings.** The anomaly plus `insertions` is the variation of the action
of the bulk theory along `η(g)`, plus the variation of the action of the theory on the defect along
the vector field `defectMC`, plus `outer`. -/
theorem reduction :
    anomaly φ ψ B Y χ hG hA hd hc L + insertions φ ψ B Y χ hd hc Z L =
      G.actionVariation φ P g hG (Nat.lt_of_lt_of_le hc (by omega))
          (G.eta (Nat.lt_of_lt_of_le hc (by omega)) hG P g) L +
        (theory G.odd A r).actionVariation (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
          hd (defectMC B Y χ hd hc hA) L + outer φ ψ B Y χ hc L := by
  let F := theory G.odd A r
  let T := test G.odd A φ ψ
  have hf := compatible G.odd A hA r
  let M := Classical.choice (presentation_exists F P (h+t+1) (F.eta hd hf P δ))
  rw [anomaly,G.ward_class φ P g hG _ L hL,F.ward_class T P δ hf hd L hL,
    outer_eq φ ψ B Y χ hd hc hL,defectMC,variation_add T Y M Z hf hd hL,
    variation_eq T Y Z hf hd hL,insertions,integral]
  abel

end HTProof.Pairing.Defect.Intrinsic
end

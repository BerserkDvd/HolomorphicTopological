module

public import HTProof.Fields.DefectCollisions
public import HTProof.Fields.DefectOriented

/-!
# The anomaly and the vector field on a defect without fields of its own

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). Here are the sums of
`DefectOriented.lean`, with the sign `faceSign`. The anomaly at the scale `L` has three parts
(`ward`):

* the terms of the bulk theory, which are the variation of its action along `η(g)`,
* the terms in which all vertices of a graph come together. They give the integral over the defect
  of `eta`, the component of the vector field on the defect (`collision_eta`),
* the terms in which a proper subset of the vertices comes together (`proper`).

If both components of the vector field are zero (`Equations`), only the last part is left
(`after_mc`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator Filter Topology Graph TensorProduct
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd P h t r} (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

/-- **The component of the vector field on the defect**, for couplings given by the presentations
`B` and `Y`: the sum of the contributions of all tuples of words with at least two words, with the
sign `faceSign` and the factor `1/n!` for `n` vertices. -/
def eta (codim : 0 < r+s) : Local G.odd h r ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, faceSign (marked e) h t r s • etaTuple codim B Y e

/-- The two equations for the couplings: `η(g) = 0` in the bulk, and `eta = 0` on the defect. -/
def Equations (compat : G.fields.Compatible) (codim : 0 < r+s) : Prop :=
  G.eta (Nat.lt_of_lt_of_le codim (by omega)) compat P g = 0 ∧ eta B Y codim = 0

/-- The terms in which all vertices of a graph come together are the integral of `eta` over the
defect. -/
theorem collision_eta :
    (faces φ B Y P.bound).collision = (integral G.odd h t r s φ).rTensor R (eta B Y hc) := by
  simp only [faces,weighted,eta,Graph.Defect.Series.collision,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  exact congrArg (faceSign (marked e) h t r s • ·) (etaTuple_eq hc B Y φ e)

variable {L : ℝ} (hL : 0 < L)
include hL

/-- **The three parts of the anomaly**: the variation of the action of the bulk along `η(g)`, the
integral of `eta` over the defect, and the terms in which a proper subset of the vertices comes
together. -/
theorem ward : let hd := Nat.lt_of_lt_of_le hc (by omega : r+s ≤ h+r+(t+s))
    anomaly φ B Y hG hc L =
      G.actionVariation φ P g hG hd (G.eta hd hG P g) L +
        (integral G.odd h t r s φ).rTensor R (eta B Y hc) + (faces φ B Y P.bound).proper L := by
  dsimp only
  rw [anomaly,G.ward_class φ P g hG _ L hL,Graph.Defect.Series.anomaly_eq _ hc hL,
    collision_eta _ _ _ hc,← add_assoc]

/-- If the two equations hold, only the terms are left in which a proper subset of the vertices
comes together. -/
theorem after_mc (he : Equations B Y hG hc) :
    anomaly φ B Y hG hc L = (faces φ B Y P.bound).proper L := by
  rw [anomaly,G.quantumDefect_of_eta_zero φ P g hG _ L hL he.1,
    Graph.Defect.Series.anomaly_eq _ hc hL,collision_eta _ _ _ hc,he.2,map_zero,zero_add,zero_add]

end HTProof.Pairing.Defect.Oriented

end

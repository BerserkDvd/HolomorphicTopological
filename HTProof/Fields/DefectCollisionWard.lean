module

public import HTProof.Fields.DefectCollisions
public import HTProof.Fields.DefectOriented

/-!
# The anomaly of a defect without own fields and the vector field

Layer F, section 7 of `SPEC.md`. The terms of the anomaly in which all vertices collapse are given by
the vector field of `DefectCollisions.lean`.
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

def eta (codim : 0 < r+s) : Local G.odd h r ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, faceSign (marked e) h t r s • etaTuple codim B Y e

def Equations (compat : G.fields.Compatible) (codim : 0 < r+s) : Prop :=
  G.eta (Nat.lt_of_lt_of_le codim (by omega)) compat P g = 0 ∧ eta B Y codim = 0

theorem collision_eta :
    (faces φ B Y P.bound).collision = (integral G.odd h t r s φ).rTensor R (eta B Y hc) := by
  simp only [faces,weighted,eta,Graph.Defect.Series.collision,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  exact congrArg (faceSign (marked e) h t r s • ·) (etaTuple_eq hc B Y φ e)

variable {L : ℝ} (hL : 0 < L)
include hL

theorem ward : let hd := Nat.lt_of_lt_of_le hc (by omega : r+s ≤ h+r+(t+s))
    anomaly φ B Y hG hc L =
      G.actionVariation φ P g hG hd (G.eta hd hG P g) L +
        (integral G.odd h t r s φ).rTensor R (eta B Y hc) + (faces φ B Y P.bound).proper L := by
  dsimp only
  rw [anomaly,G.ward_class φ P g hG _ L hL,Graph.Defect.Series.anomaly_eq _ hc hL,
    collision_eta _ _ _ hc,← add_assoc]

theorem after_mc (he : Equations B Y hG hc) :
    anomaly φ B Y hG hc L = (faces φ B Y P.bound).proper L := by
  rw [anomaly,G.quantumDefect_of_eta_zero φ P g hG _ L hL he.1,
    Graph.Defect.Series.anomaly_eq _ hc hL,collision_eta _ _ _ hc,he.2,map_zero,zero_add,zero_add]

end HTProof.Pairing.Defect.Oriented

end

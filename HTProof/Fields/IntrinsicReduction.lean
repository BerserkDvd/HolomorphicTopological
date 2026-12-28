module

public import HTProof.Fields.IntrinsicInsertion
public import HTProof.Universal.IntrinsicResidual

/-!
# Positive-scale reduction for simultaneous interactions

Section 7, towards D3 and D4. Separate the ordinary bulk and intrinsic
variations in the two MC directions. On an MC pair the remaining
identity compares proper cuts and positive-excess mixed graphs to
insertions of the mixed operation into the intrinsic theory.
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

def outer (L : ℝ) : Response σ R :=
  (expansion φ ψ B Y χ P.bound).cuts hc L + (expansion φ ψ B Y χ P.bound).residual L

def insertions (L : ℝ) : Response σ R :=
  spectators (test G.odd A φ ψ) Y Z L

include hL in
theorem outer_eq :
    (expansion φ ψ B Y χ P.bound).anomaly L =
      (integral G.odd A φ ψ).rTensor R (mixedVector B Y χ hd hc).val +
        outer φ ψ B Y χ hc L := by
  rw [Graph.Defect.Intrinsic.Series.reduction _ hc hL,add_assoc]
  exact congrArg (· + outer φ ψ B Y χ hc L) (obstruction_eta φ ψ B Y χ hc)

include hL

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

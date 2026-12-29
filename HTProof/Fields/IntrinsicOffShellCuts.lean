module

public import HTProof.Fields.IntrinsicOddSum
public import HTProof.Fields.IntrinsicCutBalance

/-!
# The Ward identity for the sums over graphs with a defect

Layer F, for statement D8 of `SPEC.md`, section 7: statement D3 for presentations of the two
couplings and the signs `faceOrientation`. The couplings are arbitrary. This is meant by off shell
in the names: the two equations need not hold. The mixed graphs are those with vertices in the bulk
and on the defect.

* `rectangle_off_shell`: the sum `rectangle` over the contracted graphs is the sum `properValue`
  over the mixed graphs in which one vertex carries the vector field, plus the sum `planeSpectators`
  over the graphs with the mixed part of the vector field at one vertex and words on the defect at
  all others.
* `anomaly_slots`: the anomaly is the sum of the variation of the action of the bulk along eta, of
  the variation of the action of the theory on the defect along `defectMC`, and of `properValue` at
  eta and `defectMC`. So it is the variation of the whole action along the vector field, that is,
  the sum over all graphs in which one vertex carries the vector field. The slots in the name are
  these vertices.

The theorem with the signs of `SPEC.md` is `wickAnomaly_variation` in `IntrinsicWickExistence.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 195000
open Operator TensorProduct Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hc : 0 < r+s) (L : ℝ)

open Koszul JetWord Graph LoopPolynomial

variable (ht : 0 < h+t) (hL : 0 < L) (hG : G.fields.Compatible) (hA : A.fields.Compatible)


include hL in
/-- The sum over the contracted graphs for arbitrary couplings: the vector field is inserted at one
vertex of the mixed graphs, and its mixed part at one vertex of the graphs on the defect. -/
theorem rectangle_off_shell :
    rectangle φ ψ B Y hc L =
      properValue φ ψ B Y hc L ht hL (G.eta (by omega) hG P g).val
          (defectMC B Y (faceOrientation h t r s) ht hc hA).val +
        planeSpectators φ ψ B Y hc L ht hL := by
  rw [rectangle_rows,properValue,planeSpectators,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := all_defect_sum (fun x : Fin (i+1) → B.Index ⊕ Y.Index =>
    insertDefect φ ψ B Y hc L x ht hL (Nat.succ_pos _) (mixedEta B Y (faceOrientation h t r s) hc))
  rw [← smul_add,← hh,← Finset.sum_add_distrib]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [row_split,bulk_row_eq φ ψ B Y hc L ht hL x (Nat.succ_pos _) hG,
    mixed_row_eq φ ψ B Y hc L ht hL x (Nat.succ_pos _),insertMarked]
  by_cases hx : (marked x)ᶜ.Nonempty
  · rw [ite_eq_left hx,ite_eq_left hx,add_zero,defect_row_eq φ ψ B Y hc L x hx,
      plane_row_eq φ ψ B Y hc L ht hL x (Nat.succ_pos _) hA,defectMC,Submodule.coe_add,map_add]
    rw [add_assoc]
    exact congrArg (_ + ·) (add_comm _ _)
  · rw [ite_eq_right hx,ite_eq_right hx,defectRow_zero φ ψ B Y hc L x hx,
      LinearMap.zero_apply,add_zero,add_zero]

include hL in
/-- **The Ward identity.** For arbitrary couplings the anomaly at the scale `L` is the variation of
the action along the vector field, which is eta in the bulk and `defectMC` on the defect. The three
terms are the variations of the sums over the graphs with bulk vertices only, with defect vertices
only, and with both. -/
theorem anomaly_slots :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA ht hc L =
      G.actionVariation φ P g hG (by omega) (G.eta (by omega) hG P g) L +
        (theory G.odd A r).actionVariation (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
          ht (defectMC B Y (faceOrientation h t r s) ht hc hA) L +
        properValue φ ψ B Y hc L ht hL (G.eta (by omega) hG P g).val
          (defectMC B Y (faceOrientation h t r s) ht hc hA).val := by
  obtain ⟨Z⟩ := presentation_exists _ P _ (mixedVector B Y (faceOrientation h t r s) ht hc)
  have he := anomaly_contractions φ ψ B Y (faceOrientation h t r s) hG hA ht hc Z hL
  rw [quotient_selected φ ψ B Y hc L ht,selected_rectangle φ ψ B Y hc L hG hA ht hL,
    rectangle_off_shell φ ψ B Y hc L ht hL hG hA,
    plane_spectators φ ψ B Y hc L ht hL hG hA Z,← add_assoc] at he
  exact add_right_cancel he

end HTProof.Pairing.Defect.Intrinsic.Volume
end

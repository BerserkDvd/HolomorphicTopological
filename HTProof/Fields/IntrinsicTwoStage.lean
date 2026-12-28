module

public import HTProof.Fields.IntrinsicJoinedCuts
public import HTProof.Fields.IntrinsicContractions
public import HTProof.Fields.IntrinsicTarget
public import HTProof.Fields.TaylorCuts

/-!
# Reindexing the interacting anomaly with defect fields

Section 7, D3. First sum over independent tuples of spectator and
collision inputs. Each term uses a connected inner matching and a
connected matching on its unused letters, with the computed signs.
The intrinsic insertion remains on the other side of the identity.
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
  (hc : 0 < r+s) (L : ℝ)

open Koszul JetWord

variable {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index)

abbrev words := Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e
abbrev parities := Sum.elim B.parity Y.parity ∘ e
abbrev coefficients := Sum.elim B.coeff Y.coeff ∘ e

theorem super : SuperCommutes (parities B Y e) (coefficients B Y e) :=
  P.tuple_super B.homogeneous Y.homogeneous e

def block (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Response σ R :=
  if (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    joinedBlock (marked e) C hc G A (ambientTest G A φ ψ) P.hbar
      (words B Y e) (parities B Y e) (coefficients B Y e) L
  else 0

def twoStage :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ C ∈ Finset.univ.erase (Finset.univ : Finset (Fin (k+2))),
      ∑ x : Fin Cᶜ.card → B.Index ⊕ Y.Index, ∑ z : Fin C.card → B.Index ⊕ Y.Index,
        block φ ψ B Y hc L C ((Taylor.splitTuple C).symm (x,z))

variable (hd : 0 < h+t)
include hd

theorem tuple_cuts :
    evaluate hc L (tuple φ ψ B Y (faceOrientation h t r s) e) =
      ∑ C ∈ Finset.univ.erase Finset.univ, block φ ψ B Y hc L C e := by
  unfold tuple
  split
  · rename_i hm
    rw [matching_cuts]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [block,ite_eq_left hm]
    exact signed_nested (marked e) C hc G A (ambientTest G A φ ψ) P.hbar (words B Y e)
      (parities B Y e) (coefficients B Y e) L hd (tuple_profile B Y e) (super B Y e) P.central
  · rename_i hm
    simp only [block,hm,↓reduceIte,map_zero,Finset.sum_const_zero]

theorem quotient_twoStage :
    quotientSum φ ψ B Y (faceOrientation h t r s) hc L = twoStage φ ψ B Y hc L := by
  change evaluate hc L (expansion φ ψ B Y (faceOrientation h t r s) P.bound) = _
  simp only [expansion,order,twoStage,map_sum,map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  simp_rw [tuple_cuts φ ψ B Y hc L _ hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← (Taylor.splitTuple C).symm.sum_comp (block φ ψ B Y hc L C),Fintype.sum_prod_type]

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible)
  (Z : Presentation (theory G.odd A r) P (h+t+1)
    (mixedVector B Y (faceOrientation h t r s) hd hc))

theorem after_mc_twoStage (hL : 0 < L)
    (he : Equations B Y (faceOrientation h t r s) hG hA hd hc) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA hd hc L =
      twoStage φ ψ B Y hc L - insertions φ ψ B Y (faceOrientation h t r s) hd hc Z L := by
  rw [anomaly_mc_contractions φ ψ B Y _ hG hA hd hc Z hL he,
    quotient_twoStage φ ψ B Y hc L hd]

end HTProof.Pairing.Defect.Intrinsic
end

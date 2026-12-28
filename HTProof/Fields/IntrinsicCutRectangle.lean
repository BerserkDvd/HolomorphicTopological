module

public import HTProof.Fields.IntrinsicCutContribution
public import HTProof.Fields.DefectTaylor

/-!
# Independent factorial weights in the proper-cut Ward identity
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 230000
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

def family : Taylor.Family (B.Index ⊕ Y.Index) (Response σ R)
  | _, 0, _, _ => 0
  | _, 1, _, _ => 0
  | i, _+2, x, y => if i = 0 then 0 else contribution φ ψ B Y hc L x y

theorem family_empty (i j : ℕ) (x : Fin i → B.Index ⊕ Y.Index) (y : Fin j → B.Index ⊕ Y.Index)
    (hs : i = 0 ∨ j < 2) : family φ ψ B Y hc L i j x y = 0 := by
  match j with
  | 0 | 1 => rfl
  | j+2 => simp [family,show i = 0 by omega]

theorem family_large (i j : ℕ) (x : Fin i → B.Index ⊕ Y.Index) (y : Fin j → B.Index ⊕ Y.Index)
    (hs : P.bound ≤ i+j) : family φ ψ B Y hc L i j x y = 0 := by
  match j with
  | 0 | 1 => rfl
  | j+2 => simp [family,contribution_large φ ψ B Y hc L x y hs]

theorem cutValue_large (C : Finset (Fin (n+1))) (e : Fin (n+1) → B.Index ⊕ Y.Index)
    (hn : P.bound ≤ n+1) : Taylor.cutValue (family φ ψ B Y hc L) e C = 0 := by
  exact family_large φ ψ B Y hc L _ _ _ _ (by simpa using hn)

def rectangle : Response σ R :=
  ∑ i ∈ Finset.range (P.bound-3), ∑ j ∈ Finset.range (P.bound-2),
    (Nat.factorial (i+1) : ℂ)⁻¹ • ((Nat.factorial (j+2) : ℂ)⁻¹ •
      ∑ x : Fin (i+1) → B.Index ⊕ Y.Index, ∑ y : Fin (j+2) → B.Index ⊕ Y.Index,
        contribution φ ψ B Y hc L x y)

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hL : 0 < L)
include hG hA hd hL

theorem cutValue_eq (C : Finset (Fin (n+1))) (hp : C ≠ Finset.univ)
    (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    Taylor.cutValue (family φ ψ B Y hc L) e C = selectedBlock φ ψ B Y hc L C e := by
  by_cases hs : C.card < 2
  · rw [selected_small φ ψ B Y hc L C e hs,Taylor.cutValue]
    exact family_empty φ ψ B Y hc L _ _ _ _ (.inr hs)
  have ho : 0 < Cᶜ.card := by
    rw [Finset.card_compl]
    exact Nat.sub_pos_of_lt (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hp))
  have aux {m} (he : C.card = m) : Taylor.cutValue (family φ ψ B Y hc L) e C =
      family φ ψ B Y hc L Cᶜ.card m (e ∘ Cᶜ.orderEmbOfFin rfl)
        (e ∘ C.orderEmbOfFin he) := by subst m; rfl
  have hi : C.card = C.card-2+2 := by omega
  rw [aux hi,family,ite_eq_right ho.ne']
  exact contribution_eq φ ψ B Y hc L C e hi ho hG hA hd hL

theorem selected_rectangle : selectedSum φ ψ B Y hc L = rectangle φ ψ B Y hc L := by
  have hh := Taylor.proper_regroup (family φ ψ B Y hc L) P.bound
    (fun C e => Taylor.cutValue (family φ ψ B Y hc L) e C)
    (family_empty φ ψ B Y hc L) (fun _ _ _ => rfl) (cutValue_large φ ψ B Y hc L)
  simp only [Taylor.weight,Taylor.total,family,Nat.succ_ne_zero,↓reduceIte] at hh
  rw [selectedSum,rectangle,← hh]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  exact (cutValue_eq φ ψ B Y hc L hG hA hd hL C (Finset.mem_erase.mp hC).1 _).symm

theorem after_mc_rectangle
    (Z : Presentation (theory G.odd A r) P (h+t+1)
      (mixedVector B Y (faceOrientation h t r s) hd hc))
    (he : Equations B Y (faceOrientation h t r s) hG hA hd hc) :
    anomaly φ ψ B Y (faceOrientation h t r s) hG hA hd hc L =
      rectangle φ ψ B Y hc L - insertions φ ψ B Y (faceOrientation h t r s) hd hc Z L := by
  rw [after_mc_selected φ ψ B Y hc L hd hG hA Z hL he,
    selected_rectangle φ ψ B Y hc L hG hA hd hL]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

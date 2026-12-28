module

public import HTProof.Fields.IntrinsicOddLast
public import HTProof.Fields.IntrinsicBulkRow

/-!
# Distinguished slots on mixed exteriors with both species
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 220000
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

open OddExtension Function
open Oriented (shift extended marks_last)
variable {z : G.SpaceAt P (h+r+(t+s)+1)}
  {w : (theory G.odd A r).SpaceAt P (h+t+1)}
  (Z : Presentation G P (h+r+(t+s)+1) z)
  (W : Presentation (theory G.odd A r) P (h+t+1) w)


variable (x : Fin (n+1) → B.Index ⊕ Y.Index)

include hG hA ht in
theorem last_word (D : Finset (Fin (n+1+1))) (y : JetWord (ι ⊕ κ) (h+r)) (j : ℕ) (a : R) :
    times a (last G A (ambientTest G A φ ψ) P.hbar L D (input B Y x)
        (Marked.crossed (∑ i, charges B Y x i) (product B Y x))
        y.label (tensorJets y.jet)) =
      evaluate G A (ambientTest G A φ ψ) P.hbar L D
        (finalWord (words B Y x) y) (finalWord (parities B Y x) j)
        (finalWord (coefficients B Y x) a) := by
  rw [last_cross,evaluate,final_comp,collect_final_any,amplitude_scalar]
  exact congrArg (interchange (∑ i, charges B Y x i)
    (degree (Sum.elim G.odd A.odd) y) • ·)
    (amplitude_last G A (ambientTest G A φ ψ) P.hbar L D (input B Y x) hG hA ht
      _ y _ _ _ (reads_owner (finalWord (input B Y x) y))).symm

theorem extended_mixed_bulk :
    ((extended x False).Nonempty ∧ (extended x False)ᶜ.Nonempty) ↔ (marked x).Nonempty := by
  constructor
  · rintro ⟨⟨i,hi⟩,_⟩
    revert hi
    refine Fin.lastCases (by simp) (fun j hj => ⟨j,?_⟩) i
    simpa [extended] using hj
  · exact fun h => ⟨extended_nonempty B Y x h,Fin.last _,by simp⟩

theorem extended_mixed_defect :
    ((extended x True).Nonempty ∧ (extended x True)ᶜ.Nonempty) ↔ (marked x)ᶜ.Nonempty := by
  constructor
  · rintro ⟨_,i,hi⟩
    revert hi
    refine Fin.lastCases (by simp) (fun j hj => ⟨j,?_⟩) i
    simpa [extended] using hj
  · rintro ⟨i,hi⟩
    exact ⟨⟨Fin.last _,by simp⟩,i.castSucc,by simpa [extended] using hi⟩

def insertMarked (ht : 0 < h+t) (hL : 0 < L) :
    Local G.odd A r ⊗[ℂ] R →ₗ[ℂ] Response σ R :=
  if (marked x)ᶜ.Nonempty then insertDefect φ ψ B Y hc L x ht hL (Nat.succ_pos _) else 0

include hG hA in
theorem picked_bulk (i : Z.Index) :
    picked φ ψ B Y L Z W (tagged x (Sum.inl i)) = (-1 : ℂ)^(h+r+(t+s)+1) •
      insertBulk φ ψ B Y hc L x ht hL (Nat.succ_pos _)
        (G.wordClass (Z.word i) ⊗ₜ[ℂ] Z.coeff i) := by
  rw [chosen_last,insertBulk]
  simp only [Sum.elim_inl,Sum.isRight_inl,Bool.false_eq_true,extended_mixed_bulk B Y x]
  split
  · rw [profile,ite_eq_right (by simp),show h+t+(r+s)+1 = h+r+(t+s)+1 by omega]
    erw [carry_tmul,bulkMap_word G A _ P.hbar L _ _ _ ht hc hL (Nat.succ_pos _) _ _ (Z.word i)]
    exact congrArg ((-1 : ℂ)^(h+r+(t+s)+1) • ·)
      (last_word φ ψ B Y L ht hG hA x _ (bulkWord κ (Z.word i)) (Z.parity i) (Z.coeff i)).symm
  · rw [LinearMap.zero_apply,smul_zero]

include hG hA in
theorem picked_defect (i : W.Index) :
    picked φ ψ B Y L Z W (tagged x (Sum.inr i)) = (-1 : ℂ)^(h+t+1) •
      insertMarked φ ψ B Y hc L x ht hL
        ((theory G.odd A r).wordClass (W.word i) ⊗ₜ[ℂ] W.coeff i) := by
  rw [chosen_last,insertMarked]
  simp only [Sum.elim_inr,Sum.isRight_inr,eq_self,extended_mixed_defect B Y x]
  split
  · rw [profile,ite_eq_left (by simp),add_zero]
    erw [insertDefect,carry_tmul,defectMap_word G A _ P.hbar L _ _ _ ht hc hL (Nat.succ_pos _) _ (W.word i)]
    exact congrArg ((-1 : ℂ)^(h+t+1) • ·)
      (last_word φ ψ B Y L ht hG hA x _ (defectWord (W.word i)) (W.parity i) (W.coeff i)).symm
  · rw [LinearMap.zero_apply,smul_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

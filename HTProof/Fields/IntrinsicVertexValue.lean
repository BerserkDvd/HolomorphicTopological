module

public import HTProof.Fields.IntrinsicOddInput
public import HTProof.Fields.IntrinsicTwoStage

/-!
# Permutation-invariant factorial expansion of the mixed volume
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

variable (e : Fin (n+1) → B.Index ⊕ Y.Index)

def value : Response σ R :=
  if (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    evaluate G A (ambientTest G A φ ψ) P.hbar L (marked e)
      (words B Y e) (parities B Y e) (coefficients B Y e)
  else 0

theorem tuple_value (hn : 0 < n) :
    integrate L (tuple φ ψ B Y (volumeOrientation h t r s) e) = value φ ψ B Y L e := by
  rw [tuple,value]
  split
  · rename_i he
    rw [map_sum,evaluate,amplitude,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      effective_term G A (ambientTest G A φ ψ) P.hbar L _ he.1 he.2 hn _ _ _ p
  · rw [map_zero]

theorem volume_value (b : ℕ) :
    (expansion φ ψ B Y (volumeOrientation h t r s) b).effective L =
      ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
        ∑ x : Fin (k+2) → B.Index ⊕ Y.Index, value φ ψ B Y L x := by
  rw [effective_eq,expansion,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [order,map_smul,map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => tuple_value φ ψ B Y L x (Nat.succ_pos _))

include ht hG hA in
theorem value_perm (π : Equiv.Perm (Fin (n+1))) :
    value φ ψ B Y L (e ∘ π.symm) = value φ ψ B Y L e := by
  have hm (i) : π i ∈ marked (e ∘ π.symm) ↔ i ∈ marked e := by simp [marked]
  have he : marked (e ∘ π.symm) = (marked e).map π.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := π.surjective i
    simp [hm]
  have hp := permute G A (ambientTest G A φ ψ) P.hbar L _ _ π hm hG hA ht _ _ _
    (tuple_profile B Y e) (super B Y e)
  rw [value,value]
  simp only [words,parities,coefficients,Function.comp_assoc] at hp ⊢
  rw [hp,he]
  simp only [← Finset.card_pos,Finset.card_compl,Finset.card_map]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

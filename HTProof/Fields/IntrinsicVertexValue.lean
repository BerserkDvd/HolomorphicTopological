module

public import HTProof.Fields.IntrinsicOddInput
public import HTProof.Fields.IntrinsicTwoStage
public import HTProof.Fields.IntrinsicVolumeDescent

/-!
# The mixed part of the effective action as a sum of symmetric functions

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed part of the effective action is the sum
over the graphs with bulk and defect vertices. For a tuple of terms of the bulk coupling and of the
coupling on the defect let `value` be the sum over the matchings of their letters at the scale `L`.
The mixed part is the sum of these values over all tuples, with the factor `1/n!` for `n` terms
(`volume_value`). The value does not depend on the order of the terms (`value_perm`). The signs of
the graphs are those of `volumeOrientation`.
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

/-- The sum over the matchings at the scale `L` for the tuple `e` of terms. It is zero if the
vertices are all in the bulk or all on the defect. -/
def value : Response σ R :=
  if (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    evaluate G A (ambientTest G A φ ψ) P.hbar L (marked e)
      (words B Y e) (parities B Y e) (coefficients B Y e)
  else 0

/-- The amplitude of a tuple of at least two terms is its value. -/
theorem tuple_value (hn : 0 < n) :
    integrate L (tuple φ ψ B Y (volumeOrientation h t r s) e) = value φ ψ B Y L e := by
  rw [tuple,value]
  split
  · rename_i he
    rw [map_sum,evaluate,amplitude,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      effective_term G A (ambientTest G A φ ψ) P.hbar L _ he.1 he.2 hn _ _ _ p
  · rw [map_zero]

/-- **The mixed part of the effective action** at the scale `L` is the sum of the values of the
tuples of `n` terms with the factor `1/n!`, over all `n` with `2 ≤ n < b`. -/
theorem volume_value (b : ℕ) :
    (expansion φ ψ B Y (volumeOrientation h t r s) b).effective L =
      ∑ k ∈ Finset.range (b-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
        ∑ x : Fin (k+2) → B.Index ⊕ Y.Index, value φ ψ B Y L x := by
  rw [effective_eq,expansion,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [order,map_smul,map_sum]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => tuple_value φ ψ B Y L x (Nat.succ_pos _))

include ht hG hA in
/-- **The value of a tuple does not depend on the order of its terms.** -/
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

module

public import HTProof.Fields.IntrinsicVolumeEvaluation
public import HTProof.Fields.IntrinsicInputSlots
public import HTProof.Fields.IntrinsicVolumeStatement

/-!
# The mixed part of the effective action depends only on the couplings

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed part of the effective action is the sum
over the graphs with bulk and defect vertices. It is defined with presentations of the two couplings
by words with coefficients. `mixedVolumeDescends`: it does not depend on the presentations, for
`h+t > 0`, `r+s > 0` and every scale `L > 0`. The signs of the graphs are those of
`volumeOrientation`.

For the proof the sum over the matchings is considered as a function of the words at the vertices
(`kernel`). It is zero for a total derivative at a vertex, and it changes by the Koszul sign if two
neighbouring letters at a vertex are exchanged. By the general statement about such functions
(`JetKernel.ordered_congr`) the sum over all tuples of terms depends only on the interactions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 99000

open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
open HTProof.Pairing.Defect.Intrinsic.Momentum
variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  [Ring R] [Algebra ℂ R] {n m k l h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField (Sum.elim G.odd A.odd) (h+r) (t+s) σ J)
  (ℏ : R) (L : ℝ) (D : Finset (Fin (n+1)))

variable (hd : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L)

/-- **The sum over the matchings as a function of the letters at `n+1` vertices.** It is set to zero
if the vertices are all in the bulk or all on the defect. It is zero for total derivatives at a
vertex and has the Koszul sign under the exchange of two neighbouring letters at a vertex. -/
def kernel (hd : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) : JetKernel G A n (Response σ R) where
  symbol D _ w a := if D.Nonempty ∧ Dᶜ.Nonempty then amplitude G A φ ℏ L D 1 w a else 0
  total_zero := by
    intro D l w a v j hv U
    split
    · rename_i hm
      exact amplitude_total G A φ ℏ L D 1 a hn hm.1 hd hc hL v j hv U
    · rfl

/-- It is multiplied by the Koszul sign if two neighbouring letters at a vertex are exchanged. -/
theorem kernel_exchanges (hd : 0 < h+t) (hc : 0 < r+s) (hL : 0 < L) (hn : 0 < n) :
    (kernel G A φ ℏ L hd hc hL hn).Exchanges := by
  intro D l w _ a y i j hij hv
  dsimp only [kernel]
  split
  · let u : Reindex w w (Equiv.swap i j) := ⟨(Lambda.adjacent i j hij hv).owner⟩
    have hx := amplitude_move G A φ ℏ L D 1 a hd u (Lambda.adjacent i j hij hv) (tensorJets y)
    rw [Equiv.symm_swap,adjacentSign _ _ _ _ hij] at hx
    rw [← rename_tensorJets,Equiv.symm_swap]
    exact hx
  · rw [LinearMap.zero_apply,LinearMap.zero_apply,smul_zero]

variable {P : Parameters R} {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (F : TestField G.odd (h+r) (t+s) σ J) (T : TestField A.odd h t σ J)

/-- The amplitude of a tuple of terms of the two couplings is the value of `kernel` at the words of
these terms and at the product of their coefficients. -/
theorem tuple_eq (hn : 0 < n) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    integrate L (tuple F T B Y (volumeOrientation h t r s) e) =
      (kernel G A (ambientTest G A F T) P.hbar L hd hc hL hn).rule
        (WordSum.letter B Y ∘ e) (List.ofFn (Sum.elim B.coeff Y.coeff ∘ e)).prod := by
  have hm : marked (WordSum.letter B Y ∘ e) = marked e := by
    ext i
    simp only [marked,Finset.mem_filter,Function.comp_apply]
    unfold WordSum.letter
    cases e i <;> rfl
  have hw : WordSum.flatten ∘ (WordSum.letter B Y ∘ e) =
      Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases e i <;> rfl
  simp only [tuple,JetKernel.rule,JetKernel.signedValue,JetKernel.value,kernel,hm]
  rw [hw]
  split
  · rename_i h
    exact effective_block G A (ambientTest G A F T) P.hbar L (marked e) hn h.1 h.2 _ _ _ (tuple_profile B Y e)
  · rw [LinearMap.zero_apply,smul_zero,map_zero,map_zero,LinearMap.zero_apply]

variable (B' : Presentation G P (h+r+(t+s)) g)
  (Y' : Presentation (theory G.odd A r) P (h+t) δ)

include hd hc hL in
/-- The terms with `k+2` vertices of the mixed part of the effective action do not depend on the
presentations. -/
theorem order_congr (k : ℕ) :
    (order F T B Y (volumeOrientation h t r s) k).effective L =
      (order F T B' Y' (volumeOrientation h t r s) k).effective L := by
  let K := kernel G A (ambientTest G A F T) P.hbar L hd hc hL (show 0 < k+1 by omega)
  have he := K.ordered_congr B B' Y Y' (.inr (kernel_exchanges G A _ _ L hd hc hL _))
  simp only [effective_eq,order,map_smul,map_sum,tuple_eq G A L hd hc hL B Y F T (Nat.succ_pos k),
    tuple_eq G A L hd hc hL B' Y' F T (Nat.succ_pos k)]
  exact congrArg ((Nat.factorial (k+2) : ℂ)⁻¹ • ·) he

end HTProof.Pairing.Defect.Intrinsic.Volume

namespace HTProof.Pairing.Defect.Intrinsic
open Operator
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {P : Parameters R}
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)
  (hd : 0 < h+t) (hc : 0 < r+s) (hG : G.fields.Compatible) (hA : A.fields.Compatible)

include hd hc in
/-- **The mixed part of the effective action depends only on the couplings** and not on their
presentations. -/
theorem mixedVolumeDescends : MixedVolumeDescends g δ := by
  intro σ J _ _ _ φ ψ B B' Y Y' L hL
  rw [Volume.effective_eq,Volume.effective_eq,expansion,expansion,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Volume.effective_eq,← Volume.effective_eq]
  exact Volume.order_congr G A L hd hc hL B Y φ ψ B' Y' k

end HTProof.Pairing.Defect.Intrinsic
end

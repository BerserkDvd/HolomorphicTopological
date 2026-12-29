module

public import HTProof.Fields.IntrinsicVertexValue
public import HTProof.Fields.DefectOddLast

/-!
# Exactly one vertex carries the odd direction

Layer F, for statement D8 of `SPEC.md`, section 7. Let `(z, w)` be a direction for the couplings
`(g, δ)`, with presentations `Z` and `W`. The couplings `g + θ z` and `δ + θ w`, with an odd
parameter `θ`, have the presentations `shift B Z` and `shift Y W`. The action of the mixed graphs is
the sum over the graphs with vertices in the bulk and on the defect. In a term of this action at the
shifted couplings every vertex carries a word of a coupling or a word of a direction.

* `picked` is the coefficient of `θ` in the term of a choice `e` of words.
* `picked_zero`: it is zero unless exactly one vertex carries a word of a direction. It is also zero
  for `n+1 ≥ P.bound - 1` vertices, if the coefficients of the directions are in the square of the
  ideal.
* `select_one`: since the terms do not depend on the order of the vertices, the sum over all choices
  for `n+1` vertices is `n+1` times the sum over the choices in which the last vertex carries the
  direction.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 210000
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

/-- The words of the couplings and the words of the directions, listed first by coupling or
direction, or first by bulk or defect. -/
abbrev exchange :
    (B.Index ⊕ Y.Index) ⊕ (Z.Index ⊕ W.Index) ≃
    (shift B Z).Index ⊕ (shift Y W).Index :=
  Equiv.sumSumSumComm B.Index Y.Index Z.Index W.Index

/-- The coefficient of `θ` in the term of the action at the shifted couplings with the words chosen
by `e`. -/
def picked
    (e : Fin (n+1) → (B.Index ⊕ Y.Index) ⊕ (Z.Index ⊕ W.Index)) :=
  (coeff P.parity).lTensor _ (value φ ψ (shift B Z) (shift Y W) L (exchange B Y Z W ∘ e))

variable (e : Fin (n+1) → (B.Index ⊕ Y.Index) ⊕ (Z.Index ⊕ W.Index))

/-- The coefficient of `θ` in the product of the coefficients of the words is zero in the two cases
of `picked_zero`. -/
theorem collected_zero
    (hz : marks (Sum.isRight ∘ e) ≠ 1 ∨
      ((∀ i, Z.coeff i ∈ P.ideal^2) ∧ (∀ i, W.coeff i ∈ P.ideal^2) ∧ P.bound ≤ n+2)) :
    coeff P.parity (collect
      (degree (Sum.elim G.odd A.odd) ∘ words (shift B Z) (shift Y W) (exchange B Y Z W ∘ e))
      (parities (shift B Z) (shift Y W) (exchange B Y Z W ∘ e))
      (coefficients (shift B Z) (shift Y W) (exchange B Y Z W ∘ e)) Finset.univ) = 0 := by
  let f := degree (Sum.elim G.odd A.odd) ∘ words (shift B Z) (shift Y W) (exchange B Y Z W ∘ e)
  let c := Sum.elim (Sum.elim B.coeff Y.coeff) (Sum.elim Z.coeff W.coeff)
  have he : (algebra P.parity).val ∘ coefficients (shift B Z) (shift Y W)
      (exchange B Y Z W ∘ e) = fun i => raised P.parity (f i) ((Sum.isRight ∘ e) i) ((c ∘ e) i) := by
    funext i
    simp only [f,words,coefficients,Function.comp_apply]
    rcases e i with (i|i)|(i|i)
    · rfl
    · rfl
    · rfl
    · change _ = raised P.parity (degree (Sum.elim G.odd A.odd) (defectWord (W.word i))) true (W.coeff i)
      rw [defect_degree]
      rfl
  obtain ⟨y,hy,hm⟩ := raised_collect P.parity f
    (parities (shift B Z) (shift Y W) (exchange B Y Z W ∘ e)) (Sum.isRight ∘ e) (c ∘ e)
  rw [coeff,LinearMap.comp_apply,AlgHom.toLinearMap_apply,collect_map,he,hy]
  by_cases hb : marks (Sum.isRight ∘ e) = 1
  · obtain ⟨hz,hw,hn⟩ := hz.resolve_left (not_not.mpr hb)
    have hmem (i) : (c ∘ e) i ∈ P.ideal^(1+((Sum.isRight ∘ e) i).toNat) := by
      simp only [Function.comp_apply]
      rcases e i with (i|i)|(i|i)
      · simpa [c,Submodule.pow_one] using B.mem i
      · simpa [c,Submodule.pow_one] using Y.mem i
      · exact hz i
      · exact hw i
    have h := hm P.ideal P.stable hmem
    rw [hb,P.nil_of_le hn,Ideal.mem_bot] at h
    rw [h,map_zero,zero_mul,map_zero]
  · exact rightCoeff_power P.parity y _ hb

/-- The coefficient of `θ` is zero unless exactly one vertex carries a word of a direction, and also
for at least `P.bound - 1` vertices if the coefficients of the directions are in the square of the
ideal. -/
theorem picked_zero
    (hz : marks (Sum.isRight ∘ e) ≠ 1 ∨
      ((∀ i, Z.coeff i ∈ P.ideal^2) ∧ (∀ i, W.coeff i ∈ P.ideal^2) ∧ P.bound ≤ n+2)) :
    picked φ ψ B Y L Z W e = 0 := by
  rw [picked,value]
  split
  · rw [evaluate,extract,collected_zero B Y Z W e hz,
      amplitude,LinearMap.sum_apply,Finset.sum_eq_zero]
    intro p _
    rw [matching_eq]
    split <;> simp
  · rw [map_zero]

include ht hG hA in
/-- **The sum over all choices of words** for `n+1` vertices is `n+1` times the sum over the choices
in which the last vertex carries a word of a direction and the others words of the couplings. -/
theorem select_one :
    ∑ e : Fin (n+1) → (shift B Z).Index ⊕ (shift Y W).Index,
      (coeff P.parity).lTensor _ (value φ ψ (shift B Z) (shift Y W) L e) =
    ((n+1 : ℕ) : ℂ) • ∑ x : Fin n → B.Index ⊕ Y.Index, ∑ y : Z.Index ⊕ W.Index,
      picked φ ψ B Y L Z W (tagged x y) := by
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin (n+1))) (exchange B Y Z W)).sum_comp]
  change ∑ e, picked φ ψ B Y L Z W e = _
  rw [← Finset.sum_filter_of_ne (p := fun e => marks (Sum.isRight ∘ e) = 1)
    (fun z _ h => by_contra fun hn => h (picked_zero φ ψ B Y L Z W z (.inl hn))),sum_single_mark]
  have hx (i : Fin (n+1)) (x : Fin n → B.Index ⊕ Y.Index) (y : Z.Index ⊕ W.Index) :
      picked φ ψ B Y L Z W (markAt i x y) = picked φ ψ B Y L Z W (tagged x y) := by
    rw [picked,picked,markAt,← Function.comp_assoc,← Equiv.symm_swap,
      value_perm φ ψ (shift B Z) (shift Y W) L ht hG hA]
  simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

module

public import HTProof.Fields.DefectOddInput

/-!
# The coefficient of the odd parameter: exactly one perturbation

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). The two couplings are shifted by
`θ` times perturbations, `g + θ z` in the bulk and `δ + θ w` on the defect. In the sum over the
graphs every vertex carries a word of a coupling or of a perturbation. Because `θ² = 0`, the
coefficient of `θ` has only the terms with exactly one perturbation (`selected_zero`). By the
symmetry in the vertices the perturbation can be put at the last vertex, and there are `n+1` equal
terms for `n+1` vertices (`select_one`). If the coefficients of `z` and `w` are in the square of the
ideal of the parameters, the terms with at least `P.bound - 1` vertices vanish as well.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Koszul JetWord Graph TensorProduct Function
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : Λ} (hL : 0 < L)
open OddExtension
variable {z : G.SpaceAt P (h+r+(t+s)+1)}
  {w : (labels G.odd h t r).SpaceAt P (h+t+1)}
  (Z : Presentation G P (h+r+(t+s)+1) z)
  (W : Presentation (labels G.odd h t r) P (h+t+1) w)

/-- The words of the couplings and of the perturbations, sorted as the words of the two shifted
couplings. -/
abbrev exchange :
    (B.Index ⊕ Y.Index) ⊕ (Z.Index ⊕ W.Index) ≃
    (shift B Z).Index ⊕ (shift Y W).Index :=
  Equiv.sumSumSumComm B.Index Y.Index Z.Index W.Index

/-- The coefficient of `θ` in the contribution of a tuple `e` of words of the couplings and of the
perturbations. -/
def selected (L : Λ)
    (e : Fin (n+1) → (B.Index ⊕ Y.Index) ⊕ (Z.Index ⊕ W.Index)) :=
  (coeff P.parity).lTensor _ (value φ (shift B Z) (shift Y W) (exchange B Y Z W ∘ e) L)

variable (e : Fin (n+1) → (B.Index ⊕ Y.Index) ⊕ (Z.Index ⊕ W.Index))

/-- The coefficient of `θ` in the product of the coefficients of the words is zero, unless exactly
one word is one of a perturbation. It is also zero if the coefficients of the perturbations are in
the square of the ideal and there are at least `P.bound - 1` vertices. -/
theorem collected_zero
    (hz : marks (Sum.isRight ∘ e) ≠ 1 ∨
      ((∀ i, Z.coeff i ∈ P.ideal^2) ∧ (∀ i, W.coeff i ∈ P.ideal^2) ∧ P.bound ≤ n+2)) :
    coeff P.parity (collect
      (degree G.odd ∘ words (shift B Z) (shift Y W) (exchange B Y Z W ∘ e))
      (parities (shift B Z) (shift Y W) (exchange B Y Z W ∘ e))
      (coefficients (shift B Z) (shift Y W) (exchange B Y Z W ∘ e)) Finset.univ) = 0 := by
  let f := degree G.odd ∘ words (shift B Z) (shift Y W) (exchange B Y Z W ∘ e)
  let c := Sum.elim (Sum.elim B.coeff Y.coeff) (Sum.elim Z.coeff W.coeff)
  have he : (algebra P.parity).val ∘ coefficients (shift B Z) (shift Y W)
      (exchange B Y Z W ∘ e) = fun i => raised P.parity (f i) ((Sum.isRight ∘ e) i) ((c ∘ e) i) := by
    funext i
    simp only [f,words,coefficients,Function.comp_apply]
    rcases e i with (i|i)|(i|i) <;> rfl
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

/-- **Only tuples with exactly one word of a perturbation contribute** to the coefficient of `θ`. If
the coefficients of the perturbations are in the square of the ideal, tuples of at least
`P.bound - 1` words do not contribute either. -/
theorem selected_zero
    (hz : marks (Sum.isRight ∘ e) ≠ 1 ∨
      ((∀ i, Z.coeff i ∈ P.ideal^2) ∧ (∀ i, W.coeff i ∈ P.ideal^2) ∧ P.bound ≤ n+2)) :
    selected φ B Y Z W L e = 0 := by
  rw [selected,value]
  split
  · rw [map_smul,Marked.evaluate,extract,collected_zero B Y Z W e hz,
      Marked.amplitude,LinearMap.sum_apply,Finset.sum_eq_zero,smul_zero]
    intro p _
    rw [Marked.matchingAmplitude_eq]
    split <;> simp
  · rw [map_zero]

include hG hc in
/-- **The coefficient of `θ` in the sum over the tuples of `n+1` words** is `n+1` times the sum over
the tuples with the perturbation at the last vertex. -/
theorem select_one :
    ∑ e : Fin (n+1) → (shift B Z).Index ⊕ (shift Y W).Index,
      (coeff P.parity).lTensor _ (value φ (shift B Z) (shift Y W) e L) =
    ((n+1 : ℕ) : ℂ) • ∑ x : Fin n → B.Index ⊕ Y.Index, ∑ y : Z.Index ⊕ W.Index,
      selected φ B Y Z W L (tagged x y) := by
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin (n+1))) (exchange B Y Z W)).sum_comp]
  change ∑ e, selected φ B Y Z W L e = _
  rw [← Finset.sum_filter_of_ne (p := fun e => marks (Sum.isRight ∘ e) = 1)
    (fun z _ h => by_contra fun hn => h (selected_zero φ B Y Z W z (.inl hn))),sum_single_mark]
  have hx (i : Fin (n+1)) (x : Fin n → B.Index ⊕ Y.Index) (y : Z.Index ⊕ W.Index) :
      selected φ B Y Z W L (markAt i x y) = selected φ B Y Z W L (tagged x y) := by
    rw [selected,selected,markAt,← Function.comp_assoc,← Equiv.symm_swap,
      value_perm φ (shift B Z) (shift Y W) hG hc]
  simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end HTProof.Pairing.Defect.Oriented
end

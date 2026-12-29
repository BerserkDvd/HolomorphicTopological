module

public import HTProof.Fields.DefectOddSelection

/-!
# The coefficient of the odd parameter: the perturbation at the last vertex

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). The couplings are shifted by `θ`
times the perturbations `z` in the bulk and `w` on the defect, and the word at the last vertex is
one of `z` or `w`. The coefficient of `θ` in the contribution of the words is the value of the
linear map `applyBulk` or `applyDefect` on this word, up to a sign (`selected_bulk`,
`selected_defect`). The sign comes from moving `θ` to the right. It is `(-1)^(d+1)` in the bulk of
dimension `d` and `(-1)^(p+1)` on the defect of dimension `p`, because the word of a perturbation
and its coefficient have together the parity `d+1` or `p+1`.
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

variable (x : Fin (n+1) → B.Index ⊕ Y.Index)

/-- A word of one of the couplings, as a word of the shifted couplings. -/
def oldIndex : B.Index ⊕ Y.Index → (shift B Z).Index ⊕ (shift Y W).Index :=
  Sum.map Sum.inl Sum.inl

/-- A word of one of the perturbations, as a word of the shifted couplings. -/
def newIndex : Z.Index ⊕ W.Index → (shift B Z).Index ⊕ (shift Y W).Index :=
  Sum.map Sum.inr Sum.inr

/-- The tuple with the words `x v` of the couplings and the word `y` of a perturbation at the last
vertex is, as a tuple of words of the shifted couplings, given by `oldIndex` and `newIndex`. -/
theorem tagged_eq (y : Z.Index ⊕ W.Index) :
    exchange B Y Z W ∘ tagged x y =
      finalWord (oldIndex B Y Z W ∘ x) (newIndex B Y Z W y) := by
  rw [tagged,final_comp]
  congr 1
  · funext i
    simp only [Function.comp_apply]
    cases x i <;> rfl
  · cases y <;> rfl

/-- The words of the couplings have the same letters, parities and coefficients in the shifted
couplings. -/
theorem old_words :
    input (shift B Z) (shift Y W) (oldIndex B Y Z W ∘ x) = input B Y x ∧
    signsAt (shift B Z) (shift Y W) (oldIndex B Y Z W ∘ x) = signsAt B Y x ∧
    scalars (shift B Z) (shift Y W) (oldIndex B Y Z W ∘ x) = base P.parity ∘ scalars B Y x := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;>
    simp only [input,signsAt,scalars,Function.comp_apply] <;> cases x i <;> rfl

/-- If the word `y` of a perturbation is at the last vertex, the coefficient of `θ` is the sum over
the matchings for the coefficient of `y` without `θ`, up to the sign for moving `θ` to the right. -/
theorem chosen_last (y : Z.Index ⊕ W.Index) :
    selected φ B Y Z W L (tagged x y) =
      if (extended x y.isRight).Nonempty then
        weightSign L (extended x y.isRight) h t r s •
          ((-1 : ℂ)^(width (extended x y.isRight) h t r s (Fin.last _)+1) •
            Marked.evaluate G φ P.hbar L (extended x y.isRight)
              (finalWord (input B Y x) (Sum.elim Z.word (liftWord ∘ W.word) y))
              (finalWord (signsAt B Y x) (Sum.elim Z.parity W.parity y))
              (finalWord (scalars B Y x) (Sum.elim Z.coeff W.coeff y)))
      else 0 := by
  obtain ⟨hw,hu,hc'⟩ := old_words B Y Z W x
  have hm (q) : extended (oldIndex B Y Z W ∘ x) q = extended x q := by
    unfold extended oldIndex
    erw [marked_map (Sum.inl : B.Index → B.Index ⊕ Z.Index) (Sum.inl : Y.Index → Y.Index ⊕ W.Index) x]
  have hy : (newIndex B Y Z W y).isRight = y.isRight := by cases y <;> rfl
  rw [selected,tagged_eq,value,marks_last,hm,hy,words,parities,coefficients,
    final_comp,final_comp,final_comp]
  unfold input at hw
  unfold signsAt at hu
  unfold scalars at hc'
  rw [hw,hu,hc']
  split
  · rw [map_smul]
    refine congrArg (weightSign L (extended x y.isRight) h t r s • ·) ?_
    cases y with
    | inl i =>
      simp only [Sum.isRight_inl,Bool.false_eq_true,Sum.elim_inl]
      rw [width,ite_eq_right (by simp [extended_last]),
        show h+t+(r+s)+1 = h+r+(t+s)+1 by omega]
      exact last_coefficient φ (P := P) (input B Y x) (signsAt B Y x) (scalars B Y x) (extended x False) (Z.word i) (Z.parity i) _ (Z.coeff i)
        (Z.degree_eq i) (Z.homogeneous i) (Z.parity i+1)
    | inr i =>
      simp only [Sum.isRight_inr,eq_self,Sum.elim_inr]
      rw [width,ite_eq_left (by simp [extended_last]),add_zero]
      exact last_coefficient φ (P := P) (input B Y x) (signsAt B Y x) (scalars B Y x) (extended x True) (liftWord (W.word i)) (W.parity i) _ (W.coeff i)
        (W.degree_eq i) (W.homogeneous i) (W.parity i+1)
  · rw [map_zero]

/-- **If the word at the last vertex is one of the perturbation in the bulk**, the coefficient of
`θ` is the value of `applyBulk` on this word, times `(-1)^(d+1)` for the dimension `d` of the
bulk. -/
theorem selected_bulk (i : Z.Index) :
    selected φ B Y Z W L (tagged x (Sum.inl i)) = (-1 : ℂ)^(h+r+(t+s)+1) •
      applyBulk φ B Y hG hc hL x (G.wordClass (Z.word i) ⊗ₜ[ℂ] Z.coeff i) := by
  rw [chosen_last,applyBulk,dite_eq_left (Nat.succ_pos _)]
  simp only [Sum.elim_inl,Sum.isRight_inl,Bool.false_eq_true]
  split
  · rw [width,ite_eq_right (by simp),show h+t+(r+s)+1 = h+r+(t+s)+1 by omega,
      LinearMap.smul_apply,LoopPolynomial.carry_tmul,Marked.bulkMap_word,lastParam,
      scalarProduct,Marked.last_word _ _ _ L _ hG hc _ _ _ _ (Z.parity i),smul_comm]
  · rw [LinearMap.zero_apply,smul_zero]

/-- **If the word at the last vertex is one of the perturbation on the defect**, the coefficient of
`θ` is the value of `applyDefect` on this word, times `(-1)^(p+1)` for the dimension `p` of the
defect. -/
theorem selected_defect (i : W.Index) :
    selected φ B Y Z W L (tagged x (Sum.inr i)) = (-1 : ℂ)^(h+t+1) •
      applyDefect φ B Y hG hc hL x ((labels G.odd h t r).wordClass (W.word i) ⊗ₜ[ℂ] W.coeff i) := by
  rw [chosen_last,applyDefect,dite_eq_left (Nat.succ_pos _)]
  simp only [Sum.elim_inr,Sum.isRight_inr,eq_self]
  rw [ite_eq_left (show (extended x True).Nonempty from ⟨Fin.last _,by simp⟩),
    width,ite_eq_left (by simp),add_zero,LinearMap.smul_apply]
  erw [LoopPolynomial.carry_tmul,Marked.defectMap_word]
  rw [lastParam,scalarProduct,Marked.last_word _ _ _ L _ hG hc _ _ _ _ (W.parity i),smul_comm]
  rfl

end HTProof.Pairing.Defect.Oriented
end

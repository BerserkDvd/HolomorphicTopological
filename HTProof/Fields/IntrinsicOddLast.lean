module

public import HTProof.Fields.IntrinsicOddSelection

/-!
# The term with the odd direction at the last vertex

Layer F, for statement D8 of `SPEC.md`, section 7. The notation is that of
`IntrinsicOddSelection.lean`. Let the last vertex carry the word `y` of a direction and let the
other vertices carry the words `x` of the couplings. `chosen_last`: the coefficient of `θ` in this
term is the term without `θ`, times `(-1)^(q+1)` for the dimension `q` of the last vertex. This is
the dimension of the bulk or of the defect. The term is zero unless there are vertices of both
kinds.

`oldIndex` and `newIndex` are the inclusions of the words of the couplings and of the directions
into the words of the shifted couplings.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 240000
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

/-- A word of the couplings as a word of the shifted couplings. -/
def oldIndex : B.Index ⊕ Y.Index → (shift B Z).Index ⊕ (shift Y W).Index :=
  Sum.map Sum.inl Sum.inl

/-- A word of the directions as a word of the shifted couplings. -/
def newIndex : Z.Index ⊕ W.Index → (shift B Z).Index ⊕ (shift Y W).Index :=
  Sum.map Sum.inr Sum.inr

theorem tagged_eq (y : Z.Index ⊕ W.Index) :
    exchange B Y Z W ∘ tagged x y =
      finalWord (oldIndex B Y Z W ∘ x) (newIndex B Y Z W y) := by
  rw [tagged,final_comp]
  congr 1
  · funext i
    simp only [Function.comp_apply]
    cases x i <;> rfl
  · cases y <;> rfl

/-- The words of the couplings keep their letters and parities in the shifted couplings, and their
coefficients do not contain `θ`. -/
theorem old_words :
    words (shift B Z) (shift Y W) (oldIndex B Y Z W ∘ x) = words B Y x ∧
    parities (shift B Z) (shift Y W) (oldIndex B Y Z W ∘ x) = parities B Y x ∧
    coefficients (shift B Z) (shift Y W) (oldIndex B Y Z W ∘ x) = base P.parity ∘ coefficients B Y x := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;>
    simp only [words,parities,coefficients,Function.comp_apply] <;> cases x i <;> rfl

/-- **The coefficient of `θ` if the last vertex carries the word `y` of a direction** and the other
vertices carry the words `x` of the couplings. It is the term without `θ`, times `(-1)^(q+1)` for
the dimension `q` of the last vertex, and zero unless there are vertices of both kinds. -/
theorem chosen_last (y : Z.Index ⊕ W.Index) :
    picked φ ψ B Y L Z W (tagged x y) =
      if (extended x y.isRight).Nonempty ∧ (extended x y.isRight)ᶜ.Nonempty then
          ((-1 : ℂ)^(width (extended x y.isRight) h t r s (Fin.last _)+1) •
            evaluate G A (ambientTest G A φ ψ) P.hbar L (extended x y.isRight)
              (finalWord (words B Y x) (Sum.elim (bulkWord κ ∘ Z.word) (defectWord ∘ W.word) y))
              (finalWord (parities B Y x) (Sum.elim Z.parity W.parity y))
              (finalWord (coefficients B Y x) (Sum.elim Z.coeff W.coeff y)))
      else 0 := by
  obtain ⟨hw,hu,hc'⟩ := old_words B Y Z W x
  have hm (q) : extended (oldIndex B Y Z W ∘ x) q = extended x q := by
    unfold extended oldIndex
    erw [Oriented.marked_map (Sum.inl : B.Index → B.Index ⊕ Z.Index) (Sum.inl : Y.Index → Y.Index ⊕ W.Index) x]
  have hy : (newIndex B Y Z W y).isRight = y.isRight := by cases y <;> rfl
  rw [picked,tagged_eq,value,marks_last,hm,hy,words,parities,coefficients,
    final_comp,final_comp,final_comp]
  unfold words at hw
  unfold parities at hu
  unfold coefficients at hc'
  rw [hw,hu,hc']
  split
  · cases y with
    | inl i =>
      simp only [Sum.isRight_inl,Bool.false_eq_true,Sum.elim_inl]
      rw [width,ite_eq_right (by simp [Oriented.extended_last]),
        show h+t+(r+s)+1 = h+r+(t+s)+1 by omega]
      exact last_coefficient G A (ambientTest G A φ ψ) L (P := P) (words B Y x) (parities B Y x) (coefficients B Y x) (extended x False) (bulkWord κ (Z.word i)) (Z.parity i) _ (Z.coeff i)
        (Z.degree_eq i) (Z.homogeneous i) (Z.parity i+1)
    | inr i =>
      simp only [Sum.isRight_inr,eq_self,Sum.elim_inr]
      rw [width,ite_eq_left (by simp [Oriented.extended_last]),add_zero]
      have he := last_coefficient G A (ambientTest G A φ ψ) L (P := P)
        (words B Y x) (parities B Y x) (coefficients B Y x) (extended x True)
        (defectWord (W.word i)) (W.parity i) (h+t+1) (W.coeff i)
        (by rw [defect_degree]; exact W.degree_eq i) (W.homogeneous i) (W.parity i+1)
      rw [defect_degree] at he
      exact he
  · rw [map_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

module

public import HTProof.Fields.IntrinsicCutRows

/-!
# Extracting the all-defect input and spectator tuples
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 155000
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

variable (ht : 0 < h+t) (hL : 0 < L) (x : Fin n → B.Index ⊕ Y.Index)
  (hn : 0 < n) (y : Fin (k+1) → B.Index ⊕ Y.Index)


theorem all_defect_sum {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : (Fin n → α ⊕ β) → M) :
    ∑ y, (if (marked y)ᶜ.Nonempty then 0 else f y) =
      ∑ y : Fin n → β, f (Sum.inr ∘ y) := by
  have hi (y : Fin n → α ⊕ β) :
      (if (marked y)ᶜ.Nonempty then 0 else f y) =
        if ¬(marked y)ᶜ.Nonempty then f y else 0 := by
    by_cases h : (marked y)ᶜ.Nonempty <;> simp [h]
  simp_rw [hi]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun y _ => (Sum.inr : β → α ⊕ β) ∘ y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro ⟨i,hi⟩
    simp [marked] at hi
  · intro x _ y _ h
    exact funext fun i => Sum.inr.inj (congrFun h i)
  · intro y hy
    have hm := (Finset.mem_filter.mp hy).2
    have he (i : Fin n) : ∃ a : β, Sum.inr a = y i := by
      cases hi : y i with
      | inr j => exact ⟨j,rfl⟩
      | inl j => exact (hm ⟨i,by simp [marked,hi]⟩).elim
    choose z hz using he
    exact ⟨z,Finset.mem_univ _,funext hz⟩


theorem right_marks (z : Fin n → Y.Index) :
    marked ((Sum.inr : Y.Index → B.Index ⊕ Y.Index) ∘ z) = Finset.univ := by
  ext
  simp [marked]

def planeInner (z : Fin (k+1) → Y.Index) : Response σ R :=
  contracted G A (ambientTest G A φ ψ) P.hbar L (Oriented.extended x True) (input B Y x)
    hc (∑ i, charges B Y x i) (product B Y x) Finset.univ
    (defectWord ∘ (Y.word ∘ z)) (Y.parity ∘ z) (Y.coeff ∘ z)

theorem plane_contribution (hx : (marked x)ᶜ.Nonempty) (z : Fin (k+1) → Y.Index) :
    contribution φ ψ B Y hc L x (Sum.inr ∘ z) = planeInner φ ψ B Y hc L x z := by
  have hm := right_marks B Y z
  have hh : isMixed x ((Sum.inr : Y.Index → B.Index ⊕ Y.Index) ∘ z) :=
    ⟨.inr (by rw [hm]; exact Finset.univ_nonempty),.inl hx⟩
  rw [contribution,ite_eq_left hh,crossing,hm,
    show (Finset.univ : Finset (Fin (k+1))).Nonempty = True from eq_true Finset.univ_nonempty]
  rfl

def planeRow : Response σ R :=
  ∑ j ∈ Finset.range (P.bound-2), (Nat.factorial (j+2) : ℂ)⁻¹ •
    ∑ z : Fin (j+2) → Y.Index, planeInner φ ψ B Y hc L x z

theorem defect_row_eq (hx : (marked x)ᶜ.Nonempty) :
    defectRow φ ψ B Y hc L x = planeRow φ ψ B Y hc L x := by
  rw [defectRow,planeRow]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  have hh (z : Fin (j+2) → B.Index ⊕ Y.Index) :
      (if (marked z).Nonempty ∧ ¬(marked z)ᶜ.Nonempty then contribution φ ψ B Y hc L x z else 0) =
        if (marked z)ᶜ.Nonempty then 0 else contribution φ ψ B Y hc L x z := by
    by_cases hz : (marked z)ᶜ.Nonempty
    · simp [hz]
    · have he : (marked z).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hz
        simp at hz
      simp [he,hz]
  simp_rw [hh,all_defect_sum,plane_contribution φ ψ B Y hc L x hx]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

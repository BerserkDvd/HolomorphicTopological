module

public import HTProof.Fields.IntrinsicWick
public import HTProof.Fields.DefectExpansion

/-!
# All orders of the simultaneous perturbation

Section 7, D2. Sum over the two presentations with a common
factorial. The two homogeneous summands are accounted for separately,
so the mixed sum has both a marked and an unmarked vertex.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct Koszul
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation)

def tuple (e : Fin (n+1) → B.Index ⊕ Y.Index) : Mixed h t r s σ R :=
  if hd : (marked e).Nonempty ∧ (marked e)ᶜ.Nonempty then
    ∑ p, term (marked e) hd.1 hd.2 G A (ambientTest G A φ ψ) χ P.hbar
      (Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

def order (k : ℕ) : Mixed h t r s σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, tuple φ ψ B Y χ e

def expansion (bound : ℕ) : Mixed h t r s σ R :=
  ∑ k ∈ Finset.range (bound-2), order φ ψ B Y χ k

theorem order_zero {b : ℕ} (hb : P.ideal^b = ⊥) (k : ℕ) (hk : b ≤ k+2) :
    order φ ψ B Y χ k = 0 := by
  have hc (i : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff i ∈ P.ideal := by
    cases i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  rw [order,Finset.sum_eq_zero,smul_zero]
  intro e _
  unfold tuple
  split
  · exact Finset.sum_eq_zero fun p _ =>
      term_cutoff _ _ _ _ _ _ _ _ _ _ _ hb (fun i => hc (e i)) hk p
  · rfl

theorem stable {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : b ≤ m) :
    expansion φ ψ B Y χ b = expansion φ ψ B Y χ m := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  exact order_zero φ ψ B Y χ hb k (by omega)

theorem independent {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : P.ideal^m = ⊥) :
    expansion φ ψ B Y χ b = expansion φ ψ B Y χ m := by
  rcases le_total b m with h|h
  · exact stable φ ψ B Y χ hb h
  · exact (stable φ ψ B Y χ hm h).symm

end HTProof.Pairing.Defect.Intrinsic
end

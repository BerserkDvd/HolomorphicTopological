module

public import HTProof.Fields.DefectWick
public import HTProof.Fields.PresentedCoupling

/-!
# The two-coupling expansion on presentations

Section 7, D2. Sum over ordered choices from the disjoint union of
the two presentations. Keep exactly the choices with a marked vertex,
so that the pure bulk part can be taken directly from D2.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect
open Operator JetWord Graph
open scoped Classical

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R}

variable {G : PairingData ι (h+r) (t+s)} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)

def marked {α β : Type} {n : ℕ} (e : Fin n → α ⊕ β) :=
  Finset.univ.filter fun i => (e i).isRight

def tuple {n : ℕ} (e : Fin (n+1) → B.Index ⊕ Y.Index) : Mixed h t r s σ R :=
  if hd : (marked e).Nonempty then
    ∑ p, term (marked e) hd G φ P.hbar
      (Sum.elim B.word (liftWord ∘ Y.word) ∘ e)
      (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

def order (k : ℕ) : Mixed h t r s σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, tuple φ B Y e

def expansion (bound : ℕ) : Mixed h t r s σ R :=
  ∑ k ∈ Finset.range (bound-2), order φ B Y k

theorem order_zero {b : ℕ} (hb : P.ideal^b = ⊥) (k : ℕ) (hk : b ≤ k+2) :
    order φ B Y k = 0 := by
  have hc (i : B.Index ⊕ Y.Index) : Sum.elim B.coeff Y.coeff i ∈ P.ideal := by
    cases i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  rw [order,Finset.sum_eq_zero,smul_zero]
  intro e _
  unfold tuple
  split
  · exact Finset.sum_eq_zero fun p _ =>
      term_cutoff _ _ _ _ _ _ _ _ hb (fun i => hc (e i)) hk p
  · rfl

theorem stable {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : b ≤ m) :
    expansion φ B Y b = expansion φ B Y m := by
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hm 2)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  exact order_zero φ B Y hb k (by omega)

theorem independent {b m : ℕ} (hb : P.ideal^b = ⊥) (hm : P.ideal^m = ⊥) :
    expansion φ B Y b = expansion φ B Y m := by
  rcases le_total b m with h|h
  · exact stable φ B Y hb h
  · exact (stable φ B Y hm h).symm

end HTProof.Pairing.Defect
end

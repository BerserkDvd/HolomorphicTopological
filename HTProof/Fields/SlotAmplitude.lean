module

public import HTProof.Fields.ConnectedAmplitude
public import HTProof.Fields.SlotCoefficient

/-!
# Effective Taylor coefficients over the original algebra

Layer D, for D3. Average over the possible positions of a single
marked word, including the field and graph signs of the swap.
No permutation invariance of the effective functional is assumed.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open JetWord Koszul OddExtension IntegralSum
open scoped Classical

variable {ι J σ R β γ : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T k : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (h : R) (L : ℝ)
  (x : Fin (k+1) → JetWord ι H) (y : JetWord ι H)

def slotAmplitude (i : Fin (k+2)) : R →ₗ[ℂ] Response σ R :=
  let w := finalWord x y ∘ Equiv.swap i (Fin.last _)
  G.slotSign w i • G.connectedAmplitude φ h w L

def slotAverage : R →ₗ[ℂ] Response σ R :=
  ((k+2 : ℕ) : ℂ)⁻¹ • ∑ i, G.slotAmplitude φ h L x y i

theorem slotAverage_apply (b : R) :
    G.slotAverage φ h L x y b =
      ((k+2 : ℕ) : ℂ)⁻¹ • ∑ i, G.slotAmplitude φ h L x y i b := by
  rw [slotAverage,LinearMap.smul_apply,LinearMap.sum_apply]

theorem slotAverage_of_constant (b : R)
    (he : ∀ i, G.slotAmplitude φ h L x y i b = G.connectedAmplitude φ h (finalWord x y) L b) :
    G.slotAverage φ h L x y b = G.connectedAmplitude φ h (finalWord x y) L b := by
  have hn : ((k+2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+1)
  rw [slotAverage_apply]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hn]

variable (P : Parameters R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)
  (hp : ∀ j, (-1 : ℂ)^(degree G.odd (X j) + v j) = (-1 : ℂ)^(H+T))
  (ht : ∀ j, P.parity (c j) = (-1 : ℂ)^v j • c j)
  (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
  (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j)

include hp ht hq hs

theorem marked_slot (i : Fin (k+2)) (e : Fin (k+1) → β) (s : γ) :
    (-1 : ℂ)^(H+T+1) • ∑ p, (coeff P.parity).lTensor _ (value (TestIntegral.effective L)
      (G.connectedTerm φ P.extend.hbar (Sum.elim X Y ∘ markAt i e s)
        (shiftedDegree v u ∘ markAt i e s) (G.extendCoeff P c Y r ∘ markAt i e s) p)) =
      G.slotAmplitude φ P.hbar L (X ∘ e) (Y s) i
        (G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y s) (r s)) := by
  rw [G.connectedAmplitude_coeff,← map_smul,G.coeff_markAt P X v c Y u r hq hs hp ht,
    map_smul,markAt,← Function.comp_assoc,tagged,final_comp]
  rfl

variable [Fintype β] [Fintype γ]

theorem markedOrder_slots (k : ℕ) :
    (-1 : ℂ)^(H+T+1) • G.markedOrder φ P X v c Y u r L k =
      (Nat.factorial (k+1) : ℂ)⁻¹ • ∑ e : Fin (k+1) → β, ∑ s : γ,
        G.slotAverage φ P.hbar L (X ∘ e) (Y s)
          (G.lastCoeff (X ∘ e) (v ∘ e) (c ∘ e) (Y s) (r s)) := by
  rw [markedOrder,sum_single_mark,smul_comm]
  simp only [Finset.smul_sum,G.marked_slot φ L P X v c Y u r hp ht hq hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [slotAverage_apply,← Finset.smul_sum,Nat.factorial_succ (k+1),
    Nat.cast_mul,mul_inv_rev,mul_smul]

end HTProof.Pairing.Operator.PairingData
end

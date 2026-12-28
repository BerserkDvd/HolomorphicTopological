module

public import HTProof.Fields.ShiftedExpansion

/-!
# Varying the effective functional over the odd extension

Layer D, for D3. Extract θ on the right, with the same convention
as the differential of eta. Moving it across the field word and
the parameter of a homogeneous direction gives the sign
(-1)^(H+T+1). The terms beyond the integrated direction have
precisely one marked vertex and at least one other vertex.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct OddExtension IntegralSum
open scoped Classical

variable {ι J σ R β γ : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  [Fintype β] [Fintype γ] {H T : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R)
  (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)

def effectiveVariation (L : ℝ) : Response σ R :=
  (coeff P.parity).lTensor _ (G.effectiveW φ P.extend.hbar (Sum.elim X Y)
    (shiftedDegree v u) (G.extendCoeff P c Y r) P.extend.bound L)

def markedOrder (L : ℝ) (k : ℕ) : Response σ R :=
  (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → β ⊕ γ with marks (Sum.isRight ∘ e) = 1,
      ∑ p, (coeff P.parity).lTensor _ (value (TestIntegral.effective L)
        (G.connectedTerm φ P.extend.hbar (Sum.elim X Y ∘ e)
          (shiftedDegree v u ∘ e) (G.extendCoeff P c Y r ∘ e) p))

theorem markedOrder_eq (L : ℝ) (k : ℕ) :
    (coeff P.parity).lTensor _ (value (TestIntegral.effective L)
      (G.connectedOrder φ P.extend.hbar (Sum.elim X Y)
        (shiftedDegree v u) (G.extendCoeff P c Y r) k)) =
      G.markedOrder φ P X v c Y u r L k := by
  simp only [connectedOrder,map_smul,map_sum,markedOrder]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro e he hn
  exact Finset.sum_eq_zero fun p _ =>
    G.shiftedTerm_zero φ P X c Y r e _ p _ (.inl fun hx => hn (Finset.mem_filter.mpr ⟨he,hx⟩))

theorem markedOrder_cutoff (L : ℝ) (k : ℕ) (hc : ∀ i, c i ∈ P.ideal)
    (hr : ∀ j, r j ∈ P.ideal^2) (hk : P.ideal^(k+3) = ⊥) :
    G.markedOrder φ P X v c Y u r L k = 0 := by
  rw [markedOrder,Finset.sum_eq_zero,smul_zero]
  exact fun e _ => Finset.sum_eq_zero fun p _ =>
    G.shiftedTerm_zero φ P X c Y r e _ p _ (.inr ⟨hc,hr,hk⟩)

theorem effectiveW_split (h : R) (b : ℕ) (L : ℝ) :
    G.effectiveW φ h X v c b L = G.interaction φ X c +
      ∑ k ∈ Finset.range (b-2), value (TestIntegral.effective L)
        (G.connectedOrder φ h X v c k) := by
  rw [effectiveW,expansion,map_add,map_sum,interaction,connectedExpansion,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TestField.vertexTerm_bare]
  simp only [TestField.vertexTerm,TestField.vertexWord,map_sum,map_smul,value_single,
    TestIntegral.effective,TestIntegral.bare]

variable (hq : ∀ j, (-1 : ℂ)^(degree G.odd (Y j) + u j) = (-1 : ℂ)^(H+T+1))
  (hs : ∀ j, P.parity (r j) = (-1 : ℂ)^u j • r j)

include hq hs

theorem interaction_shift :
    (coeff P.parity).lTensor _ (G.interaction φ (Sum.elim X Y) (G.extendCoeff P c Y r)) =
      (-1 : ℂ)^(H+T+1) • G.interaction φ Y r := by
  rw [interaction,Fintype.sum_sum_type,map_add,map_sum,map_sum,interaction,Finset.smul_sum]
  simp only [extendCoeff,Sum.elim_inl,Function.comp_apply,LinearMap.lTensor_tmul,coeff_base,
    tmul_zero,Finset.sum_const_zero,zero_add,Sum.elim_inr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,coeff_mul,coeff_base,body_base,mul_zero,zero_add,
    ← pair_gen,coeff_pair,one_mul,hs,smul_smul,← pow_add,hq,TensorProduct.tmul_smul]

theorem effectiveVariation_eq (L : ℝ) :
    G.effectiveVariation φ P X v c Y u r L =
      (-1 : ℂ)^(H+T+1) • G.interaction φ Y r +
        ∑ k ∈ Finset.range (P.extend.bound-2), G.markedOrder φ P X v c Y u r L k := by
  rw [effectiveVariation,effectiveW_split,map_add,interaction_shift _ _ _ _ _ _ u _ hq hs,map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => G.markedOrder_eq φ P X v c Y u r L k)

theorem effectiveVariation_cube (hc : ∀ i, c i ∈ P.ideal) (hr : ∀ j, r j ∈ P.ideal^2)
    (h3 : P.ideal^3 = ⊥) (L : ℝ) :
    G.effectiveVariation φ P X v c Y u r L = (-1 : ℂ)^(H+T+1) • G.interaction φ Y r := by
  rw [G.effectiveVariation_eq φ P X v c Y u r hq hs L,Finset.sum_eq_zero,add_zero]
  intro k _
  exact G.markedOrder_cutoff φ P X v c Y u r L k hc hr
    (eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_add_left 3 k)).trans h3.le))

end HTProof.Pairing.Operator.PairingData
end

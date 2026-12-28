module

public import HTProof.Fields.FiniteVariation

/-!
# Ideal filtration of the first variation

Layer D, statement D1. For a direction with coefficients in I² a
term with n slots and one mark has coefficients in I^(n+1).
Consequently one may use a smaller cutoff in the variation than
in the original Taylor sum.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct LoopPolynomial OddExtension
open scoped Classical

variable {ι R β γ : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} (G : PairingData ι H T)
  (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R) {I : Ideal R} {b : ℕ}

theorem raisedBracket_cutoff (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ)
    (a : Fin (n+1) → Bool) (r : Fin (n+1) → R) (hb : I^b = ⊥) (hτ : ∀ z ∈ I, τ z ∈ I)
    (hr : ∀ i, r i ∈ I^(1+(a i).toNat)) (hn : b ≤ n+1 + marks a) :
    G.wordBracket hd x t (fun i => raised τ (degree G.odd (x i)) (a i) (r i))
      (includeBase τ h) = 0 := by
  obtain ⟨y,hy,hm⟩ := raised_collect τ (degree G.odd ∘ x) t a r
  have hz := Ideal.pow_le_pow_right (I := I) hn
  rw [hb] at hz
  simp only [Function.comp_apply] at hy
  rw [wordBracket,gradedBracket,LinearMap.comp_apply,hy,Ideal.mem_bot.mp (hz (hm I hτ hr)),
    map_zero,zero_mul,times_zero]

variable (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (Y : γ → JetWord ι H)
  (u : γ → ℕ) (r : γ → R) (hb : I^b = ⊥) (hτ : ∀ z ∈ I, τ z ∈ I)
  (hc : ∀ i, c i ∈ I) (hr : ∀ j, r j ∈ I^2)

include hb hτ hc hr in
theorem derivativeTerm_cutoff (k : ℕ) (e : Fin (k+2) → β ⊕ γ)
    (he : marks (Sum.isRight ∘ e) = 1) (hk : b ≤ k+3) :
    G.derivativeTerm hd h τ X v c Y u r k e = 0 := by
  have hm : ∀ j : β ⊕ γ, Sum.elim c r j ∈ I^(1+j.isRight.toNat) := by
    rintro (i|j)
    · simpa [Submodule.pow_one] using hc i
    · exact hr j
  have hz := G.raisedBracket_cutoff hd h τ (Sum.elim X Y ∘ e) (shiftedDegree v u ∘ e)
    (Sum.isRight ∘ e) (Sum.elim c r ∘ e) hb hτ (fun i => hm (e i)) (by rw [he]; exact hk)
  exact (congrArg ((rightCoeff R).lTensor _) hz).trans (map_zero _)

variable [Fintype β] [Fintype γ]

include hb hτ hc hr in
theorem finiteEta_shift_cutoff (m : ℕ) (hm : b ≤ m+1) :
    (rightCoeff R).lTensor _ (G.finiteEta hd (includeBase τ h) (Sum.elim X Y)
      (shiftedDegree v u) (G.shiftedCoeff τ X c Y r) m) =
      G.firstVariation hd h τ X v c Y u r (b-1) := by
  rw [finiteEta_shift]
  symm
  unfold firstVariation
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k _ hn
  rw [Finset.mem_range] at hn
  rw [Finset.sum_eq_zero,smul_zero]
  exact fun e he => G.derivativeTerm_cutoff hd h τ X v c Y u r hb hτ hc hr k e
    (Finset.mem_filter.mp he).2 (by omega)

include hτ hc hr in
theorem finiteEta_shift_cube (h3 : I^3 = ⊥) (m : ℕ) :
    (rightCoeff R).lTensor _ (G.finiteEta hd (includeBase τ h) (Sum.elim X Y)
      (shiftedDegree v u) (G.shiftedCoeff τ X c Y r) m) = 0 := by
  by_cases hm : 3 ≤ m+1
  · rw [G.finiteEta_shift_cutoff hd h τ X v c Y u r h3 hτ hc hr m hm]
    simp [firstVariation]
  · simp [finiteEta,show m-2 = 0 by omega]

end HTProof.Pairing.Operator.PairingData
end

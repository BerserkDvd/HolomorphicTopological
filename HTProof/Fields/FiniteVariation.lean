module

public import HTProof.Fields.ThetaDegree
public import HTProof.Fields.EtaTarget

/-!
# The first variation of the vector field

Layer F, for statement D1 of `SPEC.md`. Let the interactions `g` and `ξ` be given as sums of words
with coefficients. Then `g + θ ξ` is the sum of the words of both, where the coefficients of `ξ` are
multiplied by `θ` past the fields (`present_shift`). The coefficient of `θ` on the right in `η(g + θ
ξ)` is the sum over the tuples of words with exactly one word of `ξ` (`finiteEta_shift`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Koszul JetWord TensorProduct LoopPolynomial OddExtension
open scoped Classical

variable {ι R β γ : Type} [Ring R] [Algebra ℂ R] {H T n : ℕ} (G : PairingData ι H T)
  (hd : 0 < H+T) (h : R) (τ : R →ₐ[ℂ] R)

/-- The coefficient of `θ` in a bracket is zero, unless exactly one coefficient is multiplied by
`θ`. -/
theorem wordBracket_off_single_mark (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ)
    (b : Fin (n+1) → Bool) (r : Fin (n+1) → R) (hb : marks b ≠ 1) :
    (rightCoeff R).lTensor _ (G.wordBracket hd x t
      (fun i => raised τ (degree G.odd (x i)) (b i) (r i)) (includeBase τ h)) = 0 := by
  obtain ⟨y,hy,_⟩ := raised_collect τ (degree G.odd ∘ x) t b r
  simp only [Function.comp_apply] at hy
  rw [wordBracket,gradedBracket_word,map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [gradedOutput,loopOutput,times_tmul,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,
    hy,← mul_assoc,← map_pow,← map_mul,rightCoeff_power _ _ _ hb,TensorProduct.tmul_zero]

variable [Fintype β] [Fintype γ] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
  (Y : γ → JetWord ι H) (u : γ → ℕ) (r : γ → R)

/-- The coefficients of the words of `g + θ ξ`. -/
def shiftedCoeff (i : β ⊕ γ) : Mat R :=
  raised τ (degree G.odd (Sum.elim X Y i)) (Sum.isRight i) (Sum.elim c r i)

/-- Multiplication by θ on the left crosses the fields before
multiplying the coefficient. -/
def thetaLeft : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] Mat R :=
  TensorProduct.map (reflectIn G.odd H)
    ((LinearMap.mulLeft ℂ (theta R)).comp (includeBase τ).toLinearMap)

/-- The sum of these words is `g + θ ξ`. -/
theorem present_shift :
    G.present (Sum.elim X Y) (G.shiftedCoeff τ X c Y r) =
      (includeBase τ).toLinearMap.lTensor _ (G.present X c) + G.thetaLeft τ (G.present Y r) := by
  rw [present,Fintype.sum_sum_type,present,present,map_sum,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [thetaLeft,TensorProduct.map_tmul,reflect_class,TensorProduct.smul_tmul]
  rfl

/-- The parities of the coefficients of `g + θ ξ`. -/
def shiftedDegree : β ⊕ γ → ℕ := Sum.elim v (fun j => u j + 1)

/-- The coefficient of `θ` in the bracket of a tuple of words. -/
def derivativeTerm (k : ℕ) (e : Fin (k+2) → β ⊕ γ) : In G.odd H ⊗[ℂ] R :=
  (rightCoeff R).lTensor _ (G.wordBracket hd (Sum.elim X Y ∘ e)
    (shiftedDegree v u ∘ e) (G.shiftedCoeff τ X c Y r ∘ e) (includeBase τ h))

/-- The sum of these coefficients over the tuples with exactly one word of `ξ`. -/
def firstVariation (m : ℕ) : In G.odd H ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (m-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → β ⊕ γ with marks (Sum.isRight ∘ e) = 1,
      G.derivativeTerm hd h τ X v c Y u r k e

/-- **The coefficient of `θ` in `η(g + θ ξ)`** is the sum over the tuples with exactly one word of
`ξ`. -/
theorem finiteEta_shift (m : ℕ) :
    (rightCoeff R).lTensor _ (G.finiteEta hd (includeBase τ h) (Sum.elim X Y)
      (shiftedDegree v u) (G.shiftedCoeff τ X c Y r) m) =
      G.firstVariation hd h τ X v c Y u r m := by
  simp only [finiteEta,etaOrder,map_sum,map_smul,firstVariation,derivativeTerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro e he hn
  have hb : marks (Sum.isRight ∘ e) ≠ 1 := fun hx => hn (Finset.mem_filter.mpr ⟨he,hx⟩)
  exact G.wordBracket_off_single_mark hd h τ (Sum.elim X Y ∘ e) (shiftedDegree v u ∘ e)
    (Sum.isRight ∘ e) (Sum.elim c r ∘ e) hb

end HTProof.Pairing.Operator.PairingData
end

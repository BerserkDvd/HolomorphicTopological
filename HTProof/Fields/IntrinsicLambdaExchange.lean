module

public import HTProof.Fields.IntrinsicLambdaMatching

/-!
# The exchange of two neighbouring letters in the mixed brackets

Layer F, for statement D8 of `SPEC.md`, section 7. The mixed brackets are the brackets of words in
the bulk and on the defect. For them to be defined on interactions, the exchange of two neighbouring
letters at the same vertex has to multiply them by the Koszul sign.

* `GraphExchange G A χ n` is a condition on the graphs with `n+1` vertices which implies this: for
  every matching with a connected graph which leaves a letter, the condition `MatchingTest` holds
  for the exchange, with the Koszul sign of the two letters. It contains no parameters, momenta or
  loop parameter.
* `wick_adjacent`: then the sum over all matchings is multiplied by the Koszul sign.
* `adjacent`, `polynomial_exchange`: so the conditions `WordSum.Adjacent` and
  `WordSum.PolynomialExchange` for the sums at momenta zero hold.

For the signs `faceOrientation` the condition is proved in `IntrinsicPermutationDescent.lean`
(`face_exchange`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)

/-- **The condition on the weights of the graphs for exchanging letters.** The exchange of the
neighbouring letters `i` and `j` at the same vertex multiplies the contribution of every matching
with a connected graph and a remaining letter by the Koszul sign of these letters. The contributions
are compared by the actions of the weights of the graphs on test forms (`MatchingTest`). -/
def GraphExchange (n : ℕ) : Prop :=
  ∀ (D : Finset (Fin (n+1))), D.Nonempty → Dᶜ.Nonempty →
  ∀ {l : ℕ} (w : Fin l → Fin (n+1)), Monotone w →
  ∀ (a : Fin l → ι ⊕ κ) (i j : Fin l) (hij : i.val+1 = j.val) (hv : w i = w j)
    (p : Matching w), (graph p).Connected → 0 < (unused p).card →
    MatchingTest D G A χ a
      (show Reindex w w (Equiv.swap i j) from ⟨(Lambda.adjacent i j hij hv).owner⟩) p
      (exchange (Sum.elim G.odd A.odd) (a i) (a j))

variable [Ring R] [Algebra ℂ R] (hc : 0 < r+s) (he : GraphExchange G A χ n)
include he

/-- Under the condition `GraphExchange` the exchange of two neighbouring letters at the same vertex
multiplies the sum over all matchings by their Koszul sign, for all momenta `μ`. -/
theorem wick_adjacent (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (ℏ b : R) (μ : Fin (n+1) → Lambda.Mom (h+r)) (w : Fin l → Fin (n+1))
    (hw : Monotone w) (a : Fin l → ι ⊕ κ) (i j : Fin l)
    (hij : i.val+1 = j.val) (hv : w i = w j) (P : Jets (Fin l) (h+r)) :
    wick D hd hu hc G A χ ℏ b μ (a ∘ Equiv.swap i j) w (rename (Prod.map (Equiv.swap i j) id) P) =
      exchange (Sum.elim G.odd A.odd) (a i) (a j) • wick D hd hu hc G A χ ℏ b μ a w P := by
  let u : Reindex w w (Equiv.swap i j) := ⟨(Lambda.adjacent i j hij hv).owner⟩
  rw [wick,wick,LinearMap.sum_apply,LinearMap.sum_apply,← Equiv.sum_comp u.equiv,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have ht := contribution_move D hd hu hc G A χ ℏ b μ a u p
    (Lambda.adjacent i j hij hv) _ (he D hd hu w hw a i j hij hv p) P
  rw [Equiv.symm_swap] at ht
  exact ht

/-- Under the condition `GraphExchange` the sum over the matchings in the vector field satisfies the
condition `Adjacent` for every loop parameter `ℏ`. -/
theorem adjacent (ℏ : R) : WordSum.Adjacent G A χ hc ℏ n := by
  intro D l w hw a y i j hij hv
  change WordSum.symbol G A χ hc ℏ D w _ _ = _ • WordSum.symbol G A χ hc ℏ D w _ _
  unfold WordSum.symbol
  split
  · rename_i hd
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← rename_tensorJets,Equiv.symm_swap,
      wick_adjacent G A χ hc he _ _ _ _ _ _ _ hw _ _ _ hij hv,map_smul]
  · rw [LinearMap.zero_apply,LinearMap.zero_apply,smul_zero]

/-- Under the condition `GraphExchange` the sum over the matchings in the vector field satisfies the
condition `PolynomialExchange`, with a formal loop parameter. -/
theorem polynomial_exchange : WordSum.PolynomialExchange G A χ hc n :=
  adjacent G A χ hc he _

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

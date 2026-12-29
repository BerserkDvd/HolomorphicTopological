module

public import HTProof.Fields.WordValue

/-!
# The number of loops in a bracket with a given number of inputs

Layer F, for statement F2 of `SPEC.md`, section 4. Let `d = H+T` be the dimension. Consider a
matching which contributes to a bracket with `N` inputs. If its graph has `b` loops, then
`N = 2 + (d-1) b` (`contribution_arity`), since the graph is a Laman graph. For `T > 0` the number
`b` is even (`contribution_even_loops`).

* `wordBracket_arity_zero`: the brackets with all other numbers of inputs are zero.
* `wordBracket_loops`: for `d > 1` the number of inputs determines the number `b` of loops, and the
  bracket is `ħ^b` times an expression which does not depend on the loop parameter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph Koszul JetWord TensorProduct
open scoped Classical

variable {ι : Type} {H T n l : ℕ} {G : PairingData ι H T}
  {w : Fin l → Fin (n+1)} {a : Fin l → ι} {p : Matching w} {P : Jets (Fin l) H}

/-- **The number of inputs.** If a matching contributes to a bracket with `n+1` inputs and its graph
has `b` loops, then `n+1 = 2 + (H+T-1) b`. -/
theorem contribution_arity (h : G.contribution a P p ≠ 0) (hd : 0 < H+T) :
    n + 1 = 2 + (H + T - 1) * loops (n + 1) p.val.card := by
  have hL := contribution_laman h
  have hp : 0 < p.val.card := Finset.card_pos.mpr
    (G.output_nonempty _ _ p _ (contribution_output h))
  have he := edge_bound _ (hL.connected hd hp)
  have hm := laman_degree _ hd hL
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ he)
  obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
  rw [hd', Nat.add_sub_cancel, hb] at hm
  rw [hd', Nat.add_sub_cancel, hb, loops, show n + b + 1 - (n+1) = b by omega]
  nlinarith

/-- **Only graphs with an even number of loops contribute for `T > 0`.** -/
theorem contribution_even_loops (h : G.contribution a P p ≠ 0) (hT : 0 < T) :
    Even (loops (n + 1) p.val.card) := by
  rcases Nat.even_or_odd (loops (n + 1) p.val.card) with he | ho
  · exact he
  · exact False.elim (contribution_output h (G.output_eq_zero _ _ p _ fun j K hj _ lam _ q =>
      K.I_odd_loops hT (by rw [hj]; exact ho) lam 0 q))

variable (G) (hd : 0 < H+T)

variable {R : Type} [Ring R] [Algebra ℂ R] (x : Fin (n+1) → JetWord ι H)
  (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (h : R)

/-- A bracket of words with coefficients is zero if its number of inputs is not of the form
`2 + (H+T-1) b`, with an even number `b` for `T > 0`. -/
theorem wordBracket_arity_zero
    (excluded : ∀ b : ℕ, (0 < T → Even b) → n+1 ≠ 2 + (H+T-1) * b) :
    G.wordBracket hd x t r h = 0 := by
  rw [wordBracket_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hz : G.contribution (labels x) (tensorJets (jets x)) p = 0 :=
    by_contra fun hn => excluded _ (contribution_even_loops hn) (contribution_arity hn hd)
  rw [contribution] at hz
  rw [hz, zero_tmul]

/-- **The loop parameter in a bracket** with `n+1 = 2 + (H+T-1) b` inputs, for `H+T > 1`: the
bracket is `ħ^b` times the value for `ħ = 1`. The algebra of the coefficients need not be
commutative. -/
theorem wordBracket_loops (hd' : 1 < H + T) {b : ℕ} (hb : n+1 = 2 + (H+T-1) * b) :
    G.wordBracket hd x t r h = G.wordValue x ⊗ₜ[ℂ]
      (h ^ b * collect (degree G.odd ∘ x) t r Finset.univ) := by
  rw [wordBracket_sum, wordValue, sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  change G.contribution (labels x) (tensorJets (jets x)) p ⊗ₜ[ℂ] _ = _
  by_cases h0 : G.contribution (labels x) (tensorJets (jets x)) p = 0
  · rw [h0, zero_tmul, zero_tmul]
  · have h1 := Nat.add_left_cancel ((contribution_arity h0 hd).symm.trans hb)
    rw [Nat.eq_of_mul_eq_mul_left (by omega) h1]

end HTProof.Pairing.Operator.PairingData
end

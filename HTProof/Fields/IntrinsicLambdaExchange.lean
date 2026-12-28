module

public import HTProof.Fields.IntrinsicLambdaMatching

/-!
# From graph exchange to a basis-independent deformation field

The graph condition uses scalar probes only. It involves connected
matchings with at least one surviving letter. It has no parameter
algebra, loop variable, external momentum or local quotient in it.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)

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

theorem adjacent (ℏ : R) : WordSum.Adjacent G A χ hc ℏ n := by
  intro D l w hw a y i j hij hv
  unfold WordSum.symbol
  split
  · rename_i hd
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← rename_tensorJets,Equiv.symm_swap,
      wick_adjacent G A χ hc he _ _ _ _ _ _ _ hw _ _ _ hij hv,map_smul]
  · rw [LinearMap.zero_apply,LinearMap.zero_apply,smul_zero]

theorem polynomial_exchange : WordSum.PolynomialExchange G A χ hc n :=
  adjacent G A χ hc he _

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

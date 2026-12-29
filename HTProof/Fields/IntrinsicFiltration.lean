module

public import HTProof.Fields.IntrinsicOffShellCuts
public import HTProof.Fields.DefectFiltration

/-!
# The mixed graphs with a marked vertex raise the power of the ideal

Layer F, for statement D8 of `SPEC.md`, section 7: a step for statement D4. Let the interactions `a`
in the bulk and `d` on the defect have coefficients in the power `m ≥ 1` of the ideal. The mixed
graphs are those with vertices in the bulk and on the defect. `proper_deeper`: the sum `properValue`
over the mixed graphs in which one vertex carries `a` or `d` has coefficients in the power `m+1`,
because every graph has another vertex, whose coefficient is in the ideal. The coefficients are
tested with the linear functionals `p` of the parameters which vanish on the power `m+1`.

`last_deeper` is the statement for the amplitude with fixed words at the other vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Volume
open scoped Classical
set_option maxHeartbeats 195000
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

variable (ht : 0 < h+t) (hL : 0 < L) (hG : G.fields.Compatible) (hA : A.fields.Compatible)


open Oriented (OrderAt)
variable (hm : 0 < m) (p : Module.Dual ℂ R) (hp : ∀ v ∈ P.ideal^(m+1), p v = 0)
  (x : Fin (n+1) → B.Index ⊕ Y.Index)

include hm hp

/-- The amplitude with the words `x` at the first vertices and a coefficient `z` in the power `m` of
the ideal at the last vertex has coefficients in the power `m+1`. -/
theorem last_deeper (D : Finset (Fin (n+1+1))) {l : ℕ}
    (a : Fin l → ι ⊕ κ) (U : Jets (Fin l) (h+r)) (z : R) (hz : z ∈ P.ideal^m) :
    parameterCoeff p (times z (last G A (ambientTest G A φ ψ) P.hbar L D (input B Y x)
      (Marked.crossed (∑ i, charges B Y x i) (product B Y x)) a U)) = 0 := by
  rw [last_cross,map_smul,last,LinearMap.comp_apply,amplitude,LinearMap.sum_apply,map_sum]
  have hv := Ideal.mul_mem_mul (Ideal.pow_le_self (Nat.succ_ne_zero n) (product_mem B Y x)) hz
  rw [show P.ideal * P.ideal^m = P.ideal^(m+1) by
    rw [Nat.add_comm m,Submodule.pow_add _ hm.ne',Submodule.pow_one]] at hv
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [matching_eq]
  split
  · rw [map_smul,parameterCoeff_tmul,hp _ (Ideal.mul_mem_left _ _ hv),zero_smul,smul_zero]
  · rw [map_zero]

/-- **The mixed graphs with a marked vertex have coefficients in the next power of the ideal.** -/
theorem proper_deeper {a : In G.odd (h+r) ⊗[ℂ] R} {d : Local G.odd A r ⊗[ℂ] R}
    (ha : OrderAt P m a) (hd : OrderAt P m d) :
    parameterCoeff p (properValue φ ψ B Y hc L ht hL a d) = 0 := by
  rw [properValue,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,map_sum]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun e _ => ?_
  have h₁ : parameterCoeff p (insertBulk φ ψ B Y hc L e ht hL (Nat.succ_pos _) a) = 0 := by
    rw [insertBulk]
    split
    · refine Oriented.carry_deeper p G _ ?_ ha
      intro y v hv
      erw [bulkMap_word G A _ P.hbar L _ _ _ ht hc hL (Nat.succ_pos _) _ _ y]
      exact last_deeper φ ψ B Y L hm p hp e _ _ _ _ hv
    · rw [LinearMap.zero_apply,map_zero]
  rw [map_add,h₁,zero_add,insertMarked]
  split
  · rw [insertDefect]
    refine Oriented.carry_deeper p (theory G.odd A r) _ ?_ hd
    intro y v hv
    erw [defectMap_word G A _ P.hbar L _ _ _ ht hc hL (Nat.succ_pos _) _ y]
    exact last_deeper φ ψ B Y L hm p hp e _ _ _ _ hv
  · rw [LinearMap.zero_apply,map_zero]

end HTProof.Pairing.Defect.Intrinsic.Volume
end

module

public import HTProof.Fields.DefectOddLast
public import HTProof.Fields.DefectWardSum

/-!
# The coefficient of the odd parameter in the sum over the graphs

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). The couplings are shifted by `θ`
times the perturbations `z` in the bulk and `w` on the defect, whose coefficients are in the square
of the ideal of the parameters. The coefficient of `θ` in the sum `volumes` over the graphs with a
vertex on the defect (`DefectOriented.lean`) is the function `properValue` of `DefectWardSum.lean`
at `z` and at `(-1)^(r+s) w`, up to the sign `(-1)^(d+1)` (`proper_shift`). Here `d` is the
dimension of the bulk and `r+s` the codimension of the defect. For each number `n` of vertices the
perturbation can be at any vertex. This gives a factor `n`, and `1/n!` becomes `1/(n-1)!`
(`odd_order`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Koszul JetWord Graph TensorProduct Function
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : Λ} (hL : 0 < L)
open OddExtension
variable {Lr : ℝ} (hr : 0 < Lr)
variable {z : G.SpaceAt P (h+r+(t+s)+1)}
  {w : (labels G.odd h t r).SpaceAt P (h+t+1)}
  (Z : Presentation G P (h+r+(t+s)+1) z)
  (W : Presentation (labels G.odd h t r) P (h+t+1) w)

/-- The signs for the bulk and for the defect differ by the sign `(-1)^(r+s)` of the codimension. -/
theorem sign_product (h t r s : ℕ) :
    (-1 : ℂ)^(h+r+(t+s)+1) * (-1 : ℂ)^(h+t+1) = (-1 : ℂ)^(r+s) := by
  rw [show h+r+(t+s)+1=h+t+1+(r+s) by omega,pow_add,
    mul_comm _ ((-1:ℂ)^(r+s)),mul_assoc,negOne_sq,mul_one]

/-- The sum over the words of the two perturbations at the last vertex, for given words `x v` of the
couplings at the others, is the value of the two linear maps `applyBulk` at `z` and `applyDefect` at
`(-1)^(r+s) w`, up to the sign `(-1)^(d+1)`. -/
theorem selected_sum (x : Fin (n+1) → B.Index ⊕ Y.Index) :
    (-1 : ℂ)^(h+r+(t+s)+1) • ∑ y : Z.Index ⊕ W.Index, selected φ B Y Z W L (tagged x y) =
      applyBulk φ B Y hG hc hL x z.val +
      applyDefect φ B Y hG hc hL x ((-1 : ℂ)^(r+s) • w.val) := by
  rw [Fintype.sum_sum_type,← Z.presents,← W.presents]
  erw [map_smul (applyDefect φ B Y hG hc hL x)]
  simp only [selected_bulk φ B Y hG hc hL Z W,selected_defect φ B Y hG hc hL Z W,
    ← Finset.smul_sum,smul_add,smul_smul,negOne_sq,one_smul,sign_product,
    PairingData.present,map_sum,PairingData.wordClass]
  erw [map_sum (applyDefect φ B Y hG hc hL x)]
  rfl

/-- The coefficient of `θ` for the graphs with `k+2` vertices is a sum over the `k+1` words of the
couplings, with the factor `1/(k+1)!`. -/
theorem odd_order (k : ℕ) :
    (-1 : ℂ)^(h+r+(t+s)+1) • ((Nat.factorial (k+2) : ℂ)⁻¹ •
      ∑ e : Fin (k+2) → (shift B Z).Index ⊕ (shift Y W).Index,
        (coeff P.parity).lTensor _ (value φ (shift B Z) (shift Y W) e L)) =
      (Nat.factorial (k+1) : ℂ)⁻¹ • ∑ x : Fin (k+1) → B.Index ⊕ Y.Index,
        (applyBulk φ B Y hG hc hL x z.val +
          applyDefect φ B Y hG hc hL x ((-1 : ℂ)^(r+s) • w.val)) := by
  rw [select_one φ B Y hG hc Z W,Nat.factorial_succ (k+1),Nat.cast_mul,mul_inv_rev,
    smul_smul ((_ * _) : ℂ),mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),mul_one,
    smul_comm]
  refine congrArg ((Nat.factorial (k+1) : ℂ)⁻¹ • ·) ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => selected_sum φ B Y hG hc hL Z W x

variable (hz : ∀ i, Z.coeff i ∈ P.ideal^2) (hw : ∀ i, W.coeff i ∈ P.ideal^2)
include hz hw

/-- The coefficient of `θ` is zero for graphs with `k+2` vertices if `k+3` is at least `P.bound`,
for perturbations with coefficients in the square of the ideal of the parameters. -/
theorem tail_zero (k : ℕ) (hk : P.bound ≤ k+3) :
    ∑ e : Fin (k+2) → (shift B Z).Index ⊕ (shift Y W).Index,
        (coeff P.parity).lTensor _ (value φ (shift B Z) (shift Y W) e L) = 0 := by
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin (k+2))) (exchange B Y Z W)).sum_comp]
  exact Finset.sum_eq_zero fun e _ => selected_zero φ B Y Z W e (.inr ⟨hz,hw,hk⟩)

/-- **The coefficient of `θ` in the sum over the graphs** at the shifted couplings is the function
`properValue` at `z` and `(-1)^(r+s) w`, up to the sign `(-1)^(d+1)`. -/
theorem proper_shift :
    (-1 : ℂ)^(h+r+(t+s)+1) • (coeff P.parity).lTensor _
      ((volumes φ (shift B Z) (shift Y W) P.extend.bound).effective Lr) =
    properValue φ B Y hG hc hr z.val ((-1 : ℂ)^(r+s) • w.val) := by
  rw [volumes_eq,map_sum,Finset.smul_sum]
  unfold properValue
  have hsub : P.bound-3 ≤ P.extend.bound-2 := by change _ ≤ P.bound+1-2; omega
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hsub) ?_).symm ?_
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [map_smul,map_sum,tail_zero φ B Y Z W hz hw k (by omega),smul_zero,smul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,map_sum,odd_order φ B Y hG hc hr Z W]

end HTProof.Pairing.Defect.Oriented
end

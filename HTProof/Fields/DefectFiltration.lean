module

public import HTProof.Fields.DefectWardSum

/-!
# The order in the parameters of the terms with a contraction

Layer F, for statement D4 of `SPEC.md` with a defect (section 7). Let `𝔪` be the ideal of the
parameters. An element of a space `M ⊗ R` has the order `m` if its coefficients are in `𝔪^m`
(`OrderAt`). An element which has every order is zero (`orderAt_zero`), because `𝔪` is nilpotent.

The function `properValue` of `DefectWardSum.lean` is a sum over graphs with a new vertex, which
carries an interaction `a` in the bulk or `z` on the defect, and with at least one other vertex. The
coefficients of the couplings at the other vertices are in `𝔪`. So its value has the order `m+1` if
`a` and `z` have the order `m` (`proper_deeper`). This is used to conclude that the vector field is
zero if the anomaly is zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Filter Topology Graph TensorProduct
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s)

open Koszul JetWord LoopPolynomial
variable {n k : ℕ} {L : ℝ} (hL : 0 < L)

/-- **The element `a` of `M ⊗ R` has the order `m`**: its coefficients are in the power `𝔪^m` of the
ideal of the parameters. -/
abbrev OrderAt {M : Type} [AddCommGroup M] [Module ℂ M] (P : Parameters R) (m : ℕ)
    (a : M ⊗[ℂ] R) :=
  a ∈ LinearMap.range (((P.ideal^m).restrictScalars ℂ).subtype.lTensor M)

/-- An element has the order `m` if and only if every linear function on `R` which is zero on `𝔪^m`
is zero on its coefficients. -/
theorem orderAt_iff {M : Type} [AddCommGroup M] [Module ℂ M] (P : Parameters R) (m : ℕ)
    (a : M ⊗[ℂ] R) :
    OrderAt P m a ↔
      ∀ p : Module.Dual ℂ R, (∀ r ∈ P.ideal^m, p r = 0) → parameterCoeff p a = 0 := by
  refine ⟨?_,fun h => parameterCoeff_range ((P.ideal^m).restrictScalars ℂ) (z := a) h⟩
  rintro ⟨u,rfl⟩ p hp
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.lTensor_tmul,parameterCoeff_tmul,Submodule.subtype_apply,hp _ y.prop,zero_smul]
  | add u v hu hv => rw [map_add,map_add,hu,hv,zero_add]

/-- An element which has every order is zero. -/
theorem orderAt_zero {M : Type} [AddCommGroup M] [Module ℂ M] {a : M ⊗[ℂ] R}
    (ha : ∀ m, OrderAt P (m+1) a) : a = 0 := by
  have hb := P.nil_of_le P.bound.le_succ
  refine parameterCoeff_ext fun p => (orderAt_iff P _ _).mp (ha P.bound) p ?_
  intro r hr
  rw [hb,Ideal.mem_bot] at hr
  rw [hr,map_zero]

/-- The product of the coefficients of at least one word is in the ideal of the parameters. -/
theorem scalar_mem (x : Fin (n+1) → B.Index ⊕ Y.Index) :
    scalarProduct B Y x ∈ P.ideal := by
  have hc' : ∀ i, scalars B Y x i ∈ P.ideal := by
    intro i
    simp only [scalars,Function.comp_apply]
    cases x i with
    | inl i => exact B.mem i
    | inr i => exact Y.mem i
  exact Ideal.pow_le_self (Nat.succ_ne_zero n)
    (collect_mem (degree G.odd ∘ input B Y x) (signsAt B Y x) _ hc')

variable {m : ℕ} (hm : 0 < m) (p : Module.Dual ℂ R) (hp : ∀ r ∈ P.ideal^(m+1), p r = 0)
  (x : Fin (n+1) → B.Index ⊕ Y.Index)

include hm hp

/-- The amplitude with the words of `x` at the first vertices, multiplied by a coefficient `z` in
`𝔪^m`, has coefficients in `𝔪^(m+1)`, for `m > 0`. Here `p` is a linear function which is zero on
`𝔪^(m+1)`. -/
theorem last_deeper (D : Finset (Fin (n+1+1))) {l : ℕ}
    (a : Fin l → ι) (U : Jets (Fin l) (h+r)) (z : R) (hz : z ∈ P.ideal^m) :
    parameterCoeff p (times z (Marked.last G φ P.hbar L D (input B Y x)
      (lastParam B Y x) a U)) = 0 := by
  rw [lastParam,Marked.last_cross,map_smul,Marked.last,LinearMap.comp_apply,
    Marked.amplitude,LinearMap.sum_apply,map_sum]
  have hv := Ideal.mul_mem_mul (scalar_mem B Y x) hz
  rw [show P.ideal * P.ideal^m = P.ideal^(m+1) by
    rw [Nat.add_comm m,Submodule.pow_add _ hm.ne',Submodule.pow_one]] at hv
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Marked.matchingAmplitude_eq]
  split
  · rw [map_smul,parameterCoeff_tmul,hp _ (Ideal.mul_mem_left _ _ hv),zero_smul,smul_zero]
  · rw [map_zero]

omit hm hp [LinearOrder σ] [Fintype σ] in
/-- If a linear map on interactions raises the order of the coefficients for all words, it does so
for all interactions `w` of the order `m`. -/
theorem carry_deeper {α : Type} {H T : ℕ} (A : PairingData α H T)
    (F : In A.odd H →ₗ[ℂ] Response σ R)
    (hF : ∀ y z, z ∈ P.ideal^m → parameterCoeff p (times z (F (A.wordClass y))) = 0)
    {w : In A.odd H ⊗[ℂ] R} (hw : OrderAt P m w) :
    parameterCoeff p (LoopPolynomial.carry F w) = 0 := by
  obtain ⟨u,rfl⟩ := hw
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,zero_add]
  | tmul v z =>
    rw [LinearMap.lTensor_tmul,carry_tmul]
    refine A.wordClass_induction (fun a => parameterCoeff p (times z.val (F a)) = 0)
      (by simp) (fun y => hF y _ z.prop) ?_ ?_ v
    · intro a b ha hb
      rw [map_add,map_add,map_add,ha,hb,zero_add]
    · intro c a ha
      rw [map_smul,map_smul,map_smul,ha,smul_zero]

/-- **The terms with a contraction have a higher order.** If `a` and `z` have the order `m > 0`, the
value `properValue` has the order `m+1`, that is, every linear function `p` which is zero on
`𝔪^(m+1)` is zero on it. -/
theorem proper_deeper {a : In G.odd (h+r) ⊗[ℂ] R} {z : Local G.odd h r ⊗[ℂ] R}
    (ha : OrderAt P m a) (hz : OrderAt P m z) :
    parameterCoeff p (properValue φ B Y hG hc hL a z) = 0 := by
  rw [properValue,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,map_sum]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun e _ => ?_
  have h₁ : parameterCoeff p (applyBulk φ B Y hG hc hL e a) = 0 := by
    rw [applyBulk,dite_eq_left (Nat.succ_pos _)]
    split
    · rw [LinearMap.smul_apply,map_smul]
      apply smul_eq_zero_of_right
      refine carry_deeper p G _ ?_ ha
      intro y v hv
      rw [Marked.bulkMap_word]
      exact last_deeper φ B Y hm p hp e _ _ _ _ hv
    · rw [LinearMap.zero_apply,map_zero]
  rw [map_add,h₁,zero_add,applyDefect,dite_eq_left (Nat.succ_pos _),LinearMap.smul_apply,map_smul]
  apply smul_eq_zero_of_right
  refine carry_deeper p (Pairing.Defect.labels G.odd h t r) _ ?_ hz
  intro y v hv
  erw [Marked.defectMap_word]
  exact last_deeper φ B Y hm p hp e _ _ _ _ hv

end HTProof.Pairing.Defect.Oriented
end

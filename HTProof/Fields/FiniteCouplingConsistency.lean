module

public import HTProof.Fields.FiniteCouplingVariation
public import HTProof.Fields.LeadingOrder
public import HTProof.Fields.LongestWords

/-!
# D4 for couplings on a defect which need not be small

Layer D, for statement D12 of `SPEC.md`, section 7. The anomaly vanishes on all test fields at one
scale `L > 0` if and only if the couplings are a zero of the vector field
(`FiniteCoupling.consistency`).

Let `z` and `w` be the two components of the vector field. By D3 the anomaly is, up to the sign, the
coefficient of `θ` in the action for the couplings shifted by `θ z` and `θ w`. So it vanishes if `z`
and `w` are zero.

For the converse let `I` be the ideal of the parameters, and suppose that `z` and `w` have
coefficients in `I^m`. Modulo `I^(m+1)` the anomaly is, up to signs, the sum of the integrals of `z`
and `w` and of the graphs with both kinds of vertices (`anomaly_leading`). Such a graph contributes
only if it has one vertex `z` and otherwise vertices of the coupling on the defect
(`Finite.single_bulk`). For a small coupling on the defect these graphs are of higher order. Here
they are not, because words with only bulk letters can have any coefficients. But let the test field
be zero near the defect. If such a graph does not give zero, only letters of `z` are free, that is,
not joined to another letter, and at least one letter of `z` is joined to the defect. So the number
of free letters is less than the number of letters of `z` (`Finite.mixed_probe`). Hence the sum of
the longest words of `z` has coefficients in `I^(m+1)`. By induction on the number of letters this
holds for `z`. Then the graphs are of higher order for every test field, and `w` has coefficients in
`I^(m+1)`, too (`order_succ`). The ideal is nilpotent, so `z` and `w` are zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.FiniteCoupling

open Operator TensorProduct Koszul OddExtension Graph Operator.PairingData
open Oriented (OrderAt orderAt_iff orderAt_zero order_of_longest deep_presentation)
open scoped Classical

/-- A functional of the coefficient of `θ` in a linear function of `x + θ z`. -/
theorem parameterCoeff_shift {R M ν : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M]
    {P : Parameters R} (p : Module.Dual ℂ R) {H T : ℕ} (F : PairingData ν H T)
    (I : In F.odd H →ₗ[ℂ] M) (x : In F.odd H ⊗[ℂ] R) (z : F.SpaceAt P (H+T+1)) :
    parameterCoeff (p ∘ₗ coeff P.parity) (I.rTensor _
      ((base P.parity).toLinearMap.lTensor _ x + F.moveTheta P z.val)) =
        (-1 : ℂ)^(H+T+1) • I (parameterCoeff p z.val) := by
  rw [parameterCoeff, LinearMap.lTensor_comp, ← LinearMap.comp_assoc, LinearMap.comp_apply,
    coeff_rTensor, map_add, coeff_base_tensor, zero_add, F.moveTheta_val, map_smul,
    coeff_mark_tensor, map_smul, map_smul, ← parameterCoeff, parameterCoeff_map]

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}
  (B : Defect.Presentation G P (h+r+(t+s)) g) {y : Family (Label ι κ r) h R}
  (hy : Presents G A P y δ.val) {N : ℕ} (hN : Finite.vertexBound P (.ofPresentation B) ≤ N)
  {L : ℝ} (hL : 0 < L)

include hA hy hN hL in
/-- **The leading order of the anomaly.** Let the vector field have coefficients in `I^m`. Modulo
`I^(m+1)` the anomaly is, up to signs, the sum of the integrals of the two components of the vector
field and of the coefficient of `θ` in the graphs with both kinds of vertices. -/
theorem anomaly_leading {m : ℕ} (hm : 0 < m)
    (Z : Defect.Presentation G P (h+r+(t+s)+1) (bulkEta hG (dim_pos hc) g))
    (W : Defect.Presentation (theory G.odd A r) P (h+t+1) (eta hd hc g δ))
    (hZ : ∀ i, Z.coeff i ∈ P.ideal^m) (hW : ∀ i, W.coeff i ∈ P.ideal^m)
    {p : Module.Dual ℂ R} (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) : ∃ N',
    -parameterCoeff p (Finite.anomaly φ ψ P.hbar (.ofPresentation B) y N L) =
      (-1 : ℂ)^(h+r+(t+s)+1) • G.integratedClass φ
          (parameterCoeff p (bulkEta hG (dim_pos hc) g).val) +
        (-1 : ℂ)^(h+t+1) • integral G.odd A φ ψ (parameterCoeff p (eta hd hc g δ).val) +
        parameterCoeff (p ∘ₗ coeff P.parity) ((Finite.mixedSum φ ψ P.extend.hbar
          (.ofPresentation (Oriented.shift B Z)) (.shift (theory G.odd A r) P y (.ofPresentation W))
            (wickOrientation h t r s) N').effective L) := by
  let N' := Finite.vertexBound P.extend (.ofPresentation (Oriented.shift B Z))
  have h1 := (G.weightedExpansion_leading hm hp φ (f := .ofPresentation (Oriented.shift B Z))
    (G.extendCoeff_order P _ _ _ hZ) (fun i => .inl ((Oriented.shift B Z).mem i)) _
      (wickOrder_zero (h+r+(t+s))) N' L).trans
        ((congrArg (fun x => parameterCoeff _ ((G.integratedClass φ).rTensor _ x))
          (Oriented.shift B Z).presents).trans (parameterCoeff_shift p G _ g.val _))
  have h2 := ((theory G.odd A r).weightedExpansion_leading hm hp (test G.odd A φ ψ)
    (f := .shift (theory G.odd A r) P y (.ofPresentation W))
      ((theory G.odd A r).extendCoeff_order P _ _ _ hW)
        (Finite.unpaired_of_small (hy.shift W).small) _ (wickOrder_zero (h+t)) N' L).trans
          ((congrArg (fun x => parameterCoeff _ ((integral G.odd A φ ψ).rTensor _ x))
            (hy.shift W).value_eq).trans (parameterCoeff_shift p (theory G.odd A r) _ δ.val _))
  refine ⟨N', ?_⟩
  rw [anomaly_variation hG hA hd hc φ ψ B hy hN hL, map_neg, neg_neg,
    action_eq hG hA hd hc φ ψ (Oriented.shift B Z) (hy.shift W) le_rfl hL, ← h1, ← h2,
    ← map_add, ← map_add, parameterCoeff, parameterCoeff, LinearMap.lTensor_comp]
  rfl

omit [LinearOrder σ] [Fintype σ] [Fintype J]

include hA hy hN hL

/-- **The induction step.** If the anomaly is zero on all test fields and the vector field has
coefficients in `I^(m+1)`, then they are in `I^(m+2)`. -/
theorem order_succ (h0 : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      Finite.anomaly φ ψ P.hbar (.ofPresentation B) y N L = 0)
    {m : ℕ} (hz : OrderAt P (m+1) (bulkEta hG (dim_pos hc) g).val)
    (hw : OrderAt P (m+1) (eta hd hc g δ).val) :
    OrderAt P (m+2) (bulkEta hG (dim_pos hc) g).val ∧
      OrderAt P (m+2) (eta hd hc g δ).val := by
  have hm := m.succ_pos
  have hs (k : ℕ) : (-1 : ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨Z, hZ⟩ := deep_presentation _ ⟨hz, (bulkEta hG (dim_pos hc) g).prop.2⟩
  obtain ⟨W, hW⟩ := deep_presentation _ ⟨hw, (eta hd hc g δ).prop.2⟩
  have hW' := (theory G.odd A r).extendCoeff_order P y.coeff W.word W.coeff hW
  -- the first component, on probes which are zero near the defect
  obtain ⟨Z, hZ⟩ := order_of_longest Z hZ fun n Z hZ hn p hp a q => by
    let φ := farProbe G.odd a (t+s) q
    obtain ⟨N', h1⟩ := anomaly_leading φ (.zero A.odd) hG hA hd hc B hy hN hL hm Z W hZ hW hp
    have h2 : integral G.odd A φ (.zero A.odd) = 0 :=
      (theory G.odd A r).integratedClass_zero _ (test_away φ (farProbe_away hc G.odd a q))
    have h3 : G.integratedClass φ = G.integratedClass (Probe.field G.odd a (t+s) q) :=
      G.integratedClass_translate _ _
    have h4 := congrArg (Grassmann.coeff (Probe.detector G.odd a (h+r) (t+s)).K) h1
    rw [h0 φ (.zero A.odd), h2, h3, LinearMap.zero_apply, smul_zero, add_zero, map_add,
      Finite.mixed_probe hm hp (Family.small_presentation (Oriented.shift B Z))
        (G.extendCoeff_order P _ _ _ hZ) hW' hc (Sum.forall.mpr
          ⟨fun i => .inr (G.extendCoeff_deep P B.coeff Z.word Z.coeff (.inl i) (B.mem i)),
            fun i => (hn i).imp_right (G.extendCoeff_deep P B.coeff Z.word Z.coeff (.inr i))⟩) a q,
      map_zero, neg_zero, map_zero, add_zero, map_smul, eq_comm] at h4
    unfold Probe.sample
    dsimp only
    rw [LinearMap.smul_apply, LinearMap.comp_apply, (smul_eq_zero.mp h4).resolve_left (hs _),
      smul_zero]
  have hz' : OrderAt P (m+2) (bulkEta hG (dim_pos hc) g).val :=
    (G.presented_mem _ _ _ ⟨_, _, _, _, _, Z.degree_eq, hZ, Z.homogeneous, Z.presents⟩).1
  -- the second component, on all test fields
  refine ⟨hz', (orderAt_iff _ _ _).mpr fun p hp => faithful G.odd A s _ fun φ ψ => ?_⟩
  have hZ' (i) : Z.coeff i ∈ P.ideal^(m+1) := Ideal.pow_le_pow_right (m+1).le_succ (hZ i)
  obtain ⟨N', h1⟩ := anomaly_leading φ ψ hG hA hd hc B hy hN hL hm Z W hZ' hW hp
  rw [h0 φ ψ, Finite.mixed_deep hm hp (Family.small_presentation (Oriented.shift B Z))
      (G.extendCoeff_order P _ _ _ hZ') hW' fun i =>
        G.extendCoeff_deep P B.coeff Z.word Z.coeff i (Sum.rec B.mem hZ i),
    (orderAt_iff _ _ _).mp hz' p hp, map_zero, map_zero, smul_zero, zero_add, add_zero,
    neg_zero] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left (hs _)

/-- **D4 for couplings on a defect which need not be small.** Let `L > 0`. The anomaly at the scale
`L`, computed from any presentation of the couplings, vanishes on all test fields if and only if the
couplings are a zero of the vector field. So it is enough to know it at one scale. -/
theorem consistency :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      Finite.anomaly φ ψ P.hbar (.ofPresentation B) y N L = 0) ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ eta hd hc g δ = 0 := by
  constructor
  · intro h0
    have ho (k : ℕ) : OrderAt P (k+1) (bulkEta hG (dim_pos hc) g).val ∧
        OrderAt P (k+1) (eta hd hc g δ).val := by
      induction k with
      | zero =>
        unfold OrderAt
        rw [Nat.zero_add, Submodule.pow_one]
        exact ⟨(bulkEta hG (dim_pos hc) g).prop.1, (eta hd hc g δ).prop.1⟩
      | succ k ih => exact order_succ hG hA hd hc B hy hN hL h0 ih.1 ih.2
    exact ⟨Subtype.ext (orderAt_zero fun k => (ho k).1),
      Subtype.ext (orderAt_zero fun k => (ho k).2)⟩
  · rintro ⟨h1, h2⟩ σ J _ _ _ φ ψ
    rw [anomaly_variation hG hA hd hc φ ψ B hy hN hL, h1, h2, WaveSum.shiftCoupling_zero,
      δ.shift_zero, ← action_natural hG hA hd hc φ ψ (Quantum.inclusion P) g δ hL]
    exact neg_eq_zero.mpr (coeff_base_tensor _)

end HTProof.Pairing.Defect.Intrinsic.FiniteCoupling
end

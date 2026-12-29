module

public import HTProof.Fields.OrientedWickTheory
public import HTProof.Fields.IntrinsicWickExistence

/-!
# The HT existence theorem for a linear defect without fields of its own

Layer D, for statement D8 of `SPEC.md`, section 7, for a defect without fields of its own. The bulk
is `ℂ^(h+r) × ℝ^(t+s)` and the defect `ℂ^h × ℝ^t`. The only condition on the dimensions is
`r+s > 0`, so the defect can be a point. The bulk has a free HT theory and the coupling `g`. The
coupling `δ` on the defect is an interaction with coefficients in the parameters: a polynomial in
the restrictions of the bulk fields to the defect, with all their normal holomorphic derivatives,
modulo total derivatives along the defect and constants. All sums have the signs of Wick's theorem.

The action is the sum over the connected graphs with bulk vertices only, with the sign `wickOrder`,
the integral of `δ` over the defect, which is the graph with one vertex on the defect, and the sum
over the graphs with an edge and a vertex on the defect, with the sign `mixedOrder`. The anomaly,
that is, the left side of the master equation, is the sum over the same graphs of the terms with the
heat kernel on one edge and of the kinetic terms, with the signs `masterOrder` and `mixedMaster`.
The vector field has two components. `Intrinsic.bulkEta g` is eta of the bulk theory.
`defectEta g δ` is `(-1)^(h+t)` times the sum over the tight graphs with a vertex on the defect,
with the sign `mixedMaster`. The weight of a graph is defined by the limit of its boundary terms at
small scales, which is the same as for a defect with fields and a graph without defect edges
(`withoutFields_anomalyAt`). It is computed as an integral in `Graph.Defect.Intrinsic.whole_graph`.

* `isTheory_iff`, the existence theorem: the two couplings define a perturbative theory (`IsTheory`)
  if and only if `bulkEta g = 0` and `defectEta g δ = 0`. For every pair of couplings the regulated
  sums have a limit without counterterms, the effective action, which tends to the integral of the
  couplings at small scales. The two equations are needed only for the master equation: the anomaly
  vanishes on all test fields if and only if they hold.
* `wickAnomaly_variation`: for all couplings the anomaly is minus the `θ`-coefficient on the right
  of the action at the couplings shifted by `θ` times the vector field. This is the coefficient on
  the left because the action is even, which is not a theorem here.
* `wick_consistency`: the anomaly at one scale already detects both equations.

If the defect is a point, `h = t = 0`, the coupling `δ` is an even polynomial without constant term
in the values of the bulk fields and of their holomorphic derivatives at this point, with
coefficients in the ideal of the parameters. There are no total derivatives to divide by. The part
of `defectEta g δ` linear in `δ` is the sum over the tight graphs with one vertex at the point which
leave a letter. So the constant term of the BRST transformation of `δ` is dropped, and an anomaly
which is a constant is not seen.

All integrals converge absolutely, for all graphs (`TestIntegral.integrable`,
`Graph.Defect.Diagram.integrable`). The vector field squares to zero: this is `square_zero` in
`OrientedWickSquare.lean`.

For `h+t > 0` the theorem for defects with their own fields is `Intrinsic.isTheory_iff`. The proof
here is similar. Both sums are combinations of the sums of `DefectOriented.lean`, called the
auxiliary sums below, for two rescaled theories (`wickAction_eq`, `wickAnomaly_eq`), and the
theorems about these need only `r+s > 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator TensorProduct Operator.PairingData Koszul Filter Topology OddExtension
open Graph.Defect (Diagram Series)
open Intrinsic (wickOrientation masterOrientation defectFactor masterCoeff masterCoeff_eq bulkEta
  bulkEta_quadratic square_root wickAction_split wickDefect_split)
open Complex (I)
open scoped Classical

section Sums

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)

/-- The regulated sum over connected graphs, with the signs of Wick's theorem: the graphs with bulk
vertices only, the integral of `δ` over the defect, and the graphs with an edge and a vertex on the
defect. `expansion` is the sum of the raw terms of the latter. -/
def wickRegulated (b : ℕ) (ε L : ℝ) : Response σ R :=
  IntegralSum.value (TestIntegral.regulated ε L) (G.weightedExpansion φ P.hbar B.word B.parity
      B.coeff (wickOrder (h+r+(t+s))) b) +
    interaction G.odd P h t r s δ φ +
    (orient (wickOrientation h t r s) (expansion φ B Y b)).atCutoff ε L

/-- The anomaly of the regulated sum, with the signs of Wick's theorem. The single vertex on the
defect does not contribute. -/
def wickRegulatedAnomaly (b : ℕ) (ε L : ℝ) : Response σ R :=
  IntegralSum.value (TestIntegral.defect ε L) (G.weightedExpansion φ P.hbar B.word B.parity
      B.coeff (masterOrder (h+r+(t+s))) b) +
    (orient (masterOrientation h t r s) (expansion φ B Y b)).anomalyAt ε L

variable (hG : G.fields.Compatible) (hc : 0 < r+s)

/-- **The effective action of the theory with the defect**, in terms of presentations. -/
def wickAction (L : ℝ) : Response σ R :=
  G.wickAction φ P g hG (dim_pos hc) L + interaction G.odd P h t r s δ φ +
    (orient (wickOrientation h t r s) (expansion φ B Y P.bound)).effective L

/-- The anomaly of the effective action, in terms of presentations. -/
def wickAnomaly (L : ℝ) : Response σ R :=
  G.wickDefect φ P g hG (dim_pos hc) L +
    (orient (masterOrientation h t r s) (expansion φ B Y P.bound)).anomaly L

section Limits

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

/-- D2: the regulated sums converge to the action, without counterterms. -/
theorem tendsto_wickAction {b : ℕ} (hb : P.ideal ^ b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (wickRegulated φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (wickAction φ B Y hG hc L))) := by
  have h1 := G.tendsto_wickAction φ P g hG (by omega) B.word B.parity B.coeff hb B.degree_eq
    B.mem B.homogeneous B.presents hL p
  simp only [wickRegulated, wickAction, map_add, Pairing.Defect.independent φ B Y hb P.nil]
  exact (h1.add tendsto_const_nhds).add
    ((orient (wickOrientation h t r s) (expansion φ B Y P.bound)).limit p hc hL)

/-- D3: the anomalies of the regulated sums converge. -/
theorem tendsto_wickAnomaly {b : ℕ} (hb : P.ideal ^ b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (wickRegulatedAnomaly φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (wickAnomaly φ B Y hG hc L))) := by
  have h1 := G.tendsto_wickDefect φ P g hG (by omega) B.word B.parity B.coeff hb B.degree_eq
    B.mem B.homogeneous B.presents hL p
  simp only [wickRegulatedAnomaly, wickAnomaly, map_add, Pairing.Defect.independent φ B Y hb P.nil]
  exact h1.add
    ((orient (masterOrientation h t r s) (expansion φ B Y P.bound)).anomaly_limit p hc hL)

/-- D2: at small scales the action tends to the integral of the two couplings. -/
theorem wickAction_small : Tendsto (fun L => p (wickAction φ B Y hG hc L)) (𝓝[>] 0)
    (𝓝 (p (combined G P g δ φ))) := by
  have h1 := G.wickAction_small φ P g hG (by omega) p
  have h2 := (orient (wickOrientation h t r s) (expansion φ B Y P.bound)).small p hc
  simp only [wickAction, combined, map_add]
  simpa only [add_zero] using (h1.add
    (tendsto_const_nhds (x := p (interaction G.odd P h t r s δ φ)))).add h2

end Limits

/-- The auxiliary action of the rescaled theory. -/
def actionAt (c : ℂ) (L : ℝ) : Response σ R :=
  action (G := G.scale (pairingFactor h t r s c)) φ (presentBulk B _)
    (presentLine Y _ (lineFactor h t r s c)) (G.scale_compatible _ hG) hc L

/-- The auxiliary anomaly of the rescaled theory. -/
def anomalyAt (c : ℂ) (L : ℝ) : Response σ R :=
  anomaly (G := G.scale (pairingFactor h t r s c)) φ (presentBulk B _)
    (presentLine Y _ (lineFactor h t r s c)) (G.scale_compatible _ hG) hc L

/-- The combination of the factors `lineFactor` of the two rescaled theories which occurs in the
action is one. -/
theorem lineFactor_sum (h t r s : ℕ) :
    (1 - I) / 2 * lineFactor h t r s I + (1 + I) / 2 * lineFactor h t r s (-I) = 1 := by
  unfold lineFactor
  split_ifs
  · linear_combination -Complex.I_sq
  · ring

/-- The action in terms of the auxiliary actions of the two rescaled theories. -/
theorem wickAction_eq (L : ℝ) : wickAction φ B Y hG hc L =
    ((1 - I) / 2) • actionAt φ B Y hG hc I L + ((1 + I) / 2) • actionAt φ B Y hG hc (-I) L := by
  have h1 (c : ℂ) : interaction (G.scale (pairingFactor h t r s c)).odd P h t r s
      (lineFactor h t r s c • δ) φ = lineFactor h t r s c • interaction G.odd P h t r s δ φ :=
    map_smul ((integral G.odd h t r s φ).rTensor R) _ δ.val
  have h2 : interaction G.odd P h t r s δ φ =
      ((1 - I) / 2) • interaction (G.scale (pairingFactor h t r s I)).odd P h t r s
          (lineFactor h t r s I • δ) φ +
        ((1 + I) / 2) • interaction (G.scale (pairingFactor h t r s (-I))).odd P h t r s
          (lineFactor h t r s (-I) • δ) φ := by
    rw [h1, h1, smul_smul, smul_smul, ← add_smul, lineFactor_sum, one_smul]
  have h3 : (orient (wickOrientation h t r s) (expansion φ B Y P.bound)).effective L =
      ((1 - I) / 2) • (sumAt B Y φ P.bound (fun D => volumeSign D h t r s) I).effective L +
        ((1 + I) / 2) •
          (sumAt B Y φ P.bound (fun D => volumeSign D h t r s) (-I)).effective L := by
    rw [wick_expansion B Y hc]
    unfold Series.effective
    rw [map_add, map_smul, map_smul]
  have h4 (x x' y y' z z' : Response σ R) :
      x + x' + (y + y') + (z + z') = x + y + z + (x' + y' + z') := by abel
  rw [wickAction, wickAction_split, h2, h3]
  unfold actionAt action
  rw [smul_add, smul_add, smul_add, smul_add]
  exact h4 _ _ _ _ _ _

/-- The anomaly in terms of the auxiliary anomalies of the two rescaled theories. -/
theorem wickAnomaly_eq (L : ℝ) : wickAnomaly φ B Y hG hc L =
    masterCoeff (h+r) (t+s) I • anomalyAt φ B Y hG hc I L +
      masterCoeff (h+r) (t+s) (-I) • anomalyAt φ B Y hG hc (-I) L := by
  have h1 : (orient (masterOrientation h t r s) (expansion φ B Y P.bound)).anomaly L =
      masterCoeff (h+r) (t+s) I •
          (sumAt B Y φ P.bound (fun D => faceSign D h t r s) I).anomaly L +
        masterCoeff (h+r) (t+s) (-I) •
          (sumAt B Y φ P.bound (fun D => faceSign D h t r s) (-I)).anomaly L := by
    rw [master_expansion B Y hc]
    unfold Series.anomaly
    rw [map_add, map_smul, map_smul]
  rw [wickAnomaly, wickDefect_split, h1]
  unfold anomalyAt anomaly
  rw [smul_add, smul_add, add_add_add_comm]
  rfl

end Sums

section Variation

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B B' : Presentation G P (h+r+(t+s)) g) (Y Y' : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

include hL in
/-- The effective action does not depend on the presentations. -/
theorem wickAction_independent : wickAction φ B Y hG hc L = wickAction φ B' Y' hG hc L := by
  have h1 (c : ℂ) : actionAt φ B Y hG hc c L = actionAt φ B' Y' hG hc c L :=
    action_congr (G := G.scale (pairingFactor h t r s c)) φ (presentBulk B _)
      (presentLine Y _ (lineFactor h t r s c)) (G.scale_compatible _ hG) hc hL (presentBulk B' _)
      (presentLine Y' _ _)
  rw [wickAction_eq, wickAction_eq, h1, h1]

/-- If the inserted interactions `x` in the bulk and `d` on the defect are both multiplied by a
number `a`, the sum over the graphs with one inserted interaction is multiplied by `a`. -/
theorem properValue_smul (a : ℂ) (x : In G.odd (h+r) ⊗[ℂ] R) (d : Local G.odd h r ⊗[ℂ] R) :
    properValue φ B Y hG hc hL (a • x) (a • d) = a • properValue φ B Y hG hc hL x d := by
  unfold properValue
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans (congrArg (fun y : Response σ R => (Nat.factorial (i+1) : ℂ)⁻¹ • y) ?_)
    (smul_comm _ a _)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [map_smul, map_smul, smul_add]

/-- The coupling `v δ + θ v w` is `v` times the coupling `δ + θ w`. -/
theorem shiftCoupling_smul (v : ℂ) (w : (labels G.odd h t r).SpaceAt P (h+t+1)) :
    (labels G.odd h t r).shiftCoupling P (v • δ) (v • w) =
      v • (labels G.odd h t r).shiftCoupling P δ w := by
  refine Subtype.ext ?_
  change (base P.parity).toLinearMap.lTensor _ (v • δ.val) +
    (labels G.odd h t r).moveTheta P (v • w.val) = v •
      ((base P.parity).toLinearMap.lTensor _ δ.val + (labels G.odd h t r).moveTheta P w.val)
  rw [map_smul, map_smul, smul_add]

variable (Z : Presentation G P.extend (h+r+(t+s))
    (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)))
  (W : Presentation (labels G.odd h t r) P.extend (h+t)
    ((labels G.odd h t r).shiftCoupling P δ (defectEtaOf B Y hc)))

include hL in
/-- The auxiliary anomaly of a rescaled theory is the variation of its action along the vector field
`(bulkEta, defectEta)`, up to a factor. -/
theorem anomalyAt_variation {c : ℂ} (h2 : c = I ∨ c = -I) : anomalyAt φ B Y hG hc c L =
    ((-1) ^ (h+r+(t+s)+1) * pairingFactor h t r s c) •
      (coeff P.parity).lTensor _ (actionAt φ Z W hG hc c L) := by
  let κ := pairingFactor h t r s c
  let v := lineFactor h t r s c
  let F := G.scale κ
  let X := presentBulk B κ
  let V := presentLine Y κ v
  have hF : F.fields.Compatible := G.scale_compatible κ hG
  have hd : 0 < h+r+(t+s) := Nat.lt_of_lt_of_le hc (by omega)
  let z : F.SpaceAt P (h+r+(t+s)+1) := bulkEta (G := G) hG hd g
  let w : (labels G.odd h t r).SpaceAt P (h+t+1) := defectEtaOf B Y hc
  have h3 : eta X V hc = κ • ((-1 : ℂ) ^ (r+s) • (v • w).val) := by
    refine (eta_scaled B Y hc h2).trans ?_
    change _ = κ • (-1 : ℂ) ^ (r+s) • v • w.val
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have h4 := variation_eq (G := F) φ X V hF hc hL hd (z := z) (w := v • w)
    (bulkEta_quadratic hG hd g) (Submodule.smul_mem _ _ (defectEtaOf_quadratic B Y hc))
  have h5 : anomaly (G := F) φ X V hF hc L =
      κ • variation (G := F) φ P g (v • δ) hF hc z (v • w) L := by
    rw [ward_classes (G := F) φ X V hF hc hL hd, h4, smul_add, smul_add, h3]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (map_smul _ _ _)) ?_
    · exact F.actionVariation_smul φ P g hF hd z _ hL κ (bulkEta_scaled hG h2 hd)
    · refine Eq.trans ?_ (properValue_smul (G := F) φ X V hF hc hL κ _ _)
      exact congrArg (fun x => properValue (G := F) φ X V hF hc hL x _) (bulkEta_scaled hG h2 hd)
  refine h5.trans ?_
  unfold variation
  rw [smul_smul, mul_comm κ]
  refine congrArg (fun x => (_ * κ) • (coeff P.parity).lTensor _ x) ?_
  refine (congrArg (fun x => atClass (G := F) φ P.extend _ x hF hc L)
    (shiftCoupling_smul v w)).trans ?_
  exact atClass_eq (G := F) φ (presentBulk Z κ) (presentLine W κ v) hF hc hL

end Variation

section Consistency

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

/-- The combinations of the factors of the two rescaled theories which occur in the anomaly are the
signs `(-1)^(h+r+t+s)` and `(-1)^(h+t)`. -/
theorem factor_sums (h t r s : ℕ) :
    masterCoeff (h+r) (t+s) I * pairingFactor h t r s I +
        masterCoeff (h+r) (t+s) (-I) * pairingFactor h t r s (-I) = (-1) ^ (h+r+(t+s)) ∧
      masterCoeff (h+r) (t+s) I *
          ((-1) ^ (r+s) * (pairingFactor h t r s I * lineFactor h t r s I)) +
        masterCoeff (h+r) (t+s) (-I) *
          ((-1) ^ (r+s) * (pairingFactor h t r s (-I) * lineFactor h t r s (-I))) =
        (-1) ^ (h+t) := by
  have h1 := masterCoeff_eq (h := h+r) (t := t+s) (c := I) Complex.I_sq
  have h2 := masterCoeff_eq (h := h+r) (t := t+s) (c := -I) (square_root (.inr rfl))
  have h3 := lineFactor_sum h t r s
  have h4 : (-1 : ℂ) ^ (h+r+(t+s)) = (-1) ^ (r+s) * (-1) ^ (h+t) := by
    rw [← pow_add]
    congr 1
    omega
  rw [pow_succ] at h1 h2
  constructor
  · linear_combination -(-1 : ℂ) ^ (h+r+(t+s)) * h1 - (-1 : ℂ) ^ (h+r+(t+s)) * h2 -
      (masterCoeff (h+r) (t+s) I * pairingFactor h t r s I +
        masterCoeff (h+r) (t+s) (-I) * pairingFactor h t r s (-I)) * negOne_sq (h+r+(t+s))
  · linear_combination -((-1 : ℂ) ^ (r+s) * (masterCoeff (h+r) (t+s) I * pairingFactor h t r s I *
        lineFactor h t r s I + masterCoeff (h+r) (t+s) (-I) * pairingFactor h t r s (-I) *
          lineFactor h t r s (-I))) * negOne_sq (h+r+(t+s)) -
      (-1 : ℂ) ^ (r+s) * (-1) ^ (h+r+(t+s)) * lineFactor h t r s I * h1 -
      (-1 : ℂ) ^ (r+s) * (-1) ^ (h+r+(t+s)) * lineFactor h t r s (-I) * h2 +
      (-1 : ℂ) ^ (r+s) * (-1) ^ (h+r+(t+s)) * h3 + (-1 : ℂ) ^ (r+s) * h4 +
      (-1 : ℂ) ^ (h+t) * negOne_sq (r+s)

section Leading

variable {m : ℕ} (hm : 0 < m) (p : Module.Dual ℂ R) (hp : ∀ x ∈ P.ideal ^ (m+1), p x = 0)

include hL hm hp

/-- The leading part of the auxiliary anomaly. -/
theorem anomaly_mod (hd : 0 < h+r+(t+s)) (hz : OrderAt P m (G.eta hd hG P g).val)
    (hw : OrderAt P m (eta B Y hc)) : parameterCoeff p (anomaly φ B Y hG hc L) =
      G.integratedClass φ (parameterCoeff p (G.eta hd hG P g).val) +
        integral G.odd h t r s φ (parameterCoeff p (eta B Y hc)) := by
  rw [ward_classes φ B Y hG hc hL hd, map_add, map_add, proper_deeper φ B Y hG hc hL hm p hp hz hw,
    add_zero, parameterCoeff_map, parameterCoeff_map]
  exact congrArg (· + _) (congrArg (TensorProduct.rid ℂ (Grassmann σ))
    (G.actionVariation_mod φ P g hG hd _ L hL hm ⟨hz, (G.eta hd hG P g).prop.2⟩ p hp))

/-- The leading part of the anomaly. -/
theorem wickAnomaly_mod
    (hz : OrderAt P m (bulkEta hG (dim_pos hc) g).val)
    (hw : OrderAt P m (defectEtaOf B Y hc).val) :
    parameterCoeff p (wickAnomaly φ B Y hG hc L) =
      (-1 : ℂ) ^ (h+r+(t+s)) • G.integratedClass φ
          (parameterCoeff p (bulkEta hG (dim_pos hc) g).val) +
        (-1 : ℂ) ^ (h+t) •
          integral G.odd h t r s φ (parameterCoeff p (defectEtaOf B Y hc).val) := by
  have hd : 0 < h+r+(t+s) := Nat.lt_of_lt_of_le hc (by omega)
  have h1 {c : ℂ} (h2 : c = I ∨ c = -I) : parameterCoeff p (anomalyAt φ B Y hG hc c L) =
      pairingFactor h t r s c • G.integratedClass φ (parameterCoeff p (bulkEta hG hd g).val) +
        ((-1) ^ (r+s) * (pairingFactor h t r s c * lineFactor h t r s c)) •
          integral G.odd h t r s φ (parameterCoeff p (defectEtaOf B Y hc).val) := by
    refine (anomaly_mod (G := G.scale (pairingFactor h t r s c)) φ (presentBulk B _)
      (presentLine Y _ (lineFactor h t r s c)) (G.scale_compatible _ hG) hc hL hm p hp hd
      (Set.mem_of_eq_of_mem (bulkEta_scaled hG h2 hd) (Submodule.smul_mem _ _ hz))
      (Set.mem_of_eq_of_mem (eta_scaled B Y hc h2) (Submodule.smul_mem _ _ hw))).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg (fun x => G.integratedClass φ (parameterCoeff p x))
        (bulkEta_scaled hG h2 hd)).trans ?_
      exact (congrArg _ (map_smul (parameterCoeff p) _ _)).trans (map_smul _ _ _)
    · refine (congrArg (fun x => integral G.odd h t r s φ (parameterCoeff p x))
        (eta_scaled B Y hc h2)).trans ?_
      exact (congrArg _ (map_smul (parameterCoeff p) _ _)).trans (map_smul _ _ _)
  obtain ⟨h3, h4⟩ := factor_sums h t r s
  rw [wickAnomaly_eq, map_add, map_smul, map_smul, h1 (.inl rfl), h1 (.inr rfl), smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul, h3, h4]

end Leading

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
include hL in
/-- **D4 with the signs of Wick's theorem.** The anomaly vanishes on all test fields at one scale if
and only if the couplings are a zero of the vector field. -/
theorem wickAnomaly_iff :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J), wickAnomaly φ B Y hG hc L = 0) ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ defectEtaOf B Y hc = 0 := by
  have hd : 0 < h+r+(t+s) := Nat.lt_of_lt_of_le hc (by omega)
  constructor
  · intro h0
    let z := bulkEta hG hd g
    let w := defectEtaOf B Y hc
    have ho (k : ℕ) : OrderAt P (k+1) z.val ∧ OrderAt P (k+1) w.val := by
      induction k with
      | zero =>
        rw [Nat.zero_add]
        unfold OrderAt
        rw [Submodule.pow_one]
        exact ⟨z.prop.1, w.prop.1⟩
      | succ k ih =>
        have he (p : Module.Dual ℂ R) (hp : ∀ x ∈ P.ideal ^ (k+1+1), p x = 0) :
            parameterCoeff p z.val = 0 ∧ parameterCoeff p w.val = 0 := by
          have ha {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
              (φ : TestField G.odd (h+r) (t+s) σ J) :
              G.integratedClass φ ((-1 : ℂ) ^ (h+r+(t+s)) • parameterCoeff p z.val) +
                integral G.odd h t r s φ ((-1 : ℂ) ^ (h+t) • parameterCoeff p w.val) = 0 := by
            refine (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)).trans ?_
            refine (wickAnomaly_mod φ B Y hG hc hL (Nat.succ_pos k) p hp ih.1 ih.2).symm.trans ?_
            rw [h0 φ, map_zero]
          have hb := separate_bulk G hc _ _ fun φ => ha φ
          have hb' : (-1 : ℂ) ^ (h+t) • parameterCoeff p w.val = 0 := by
            refine faithful G.odd t s _ fun φ => ?_
            have := ha φ
            rwa [hb, map_zero, zero_add] at this
          exact ⟨(smul_eq_zero.mp hb).resolve_left (sign_ne_zero _),
            (smul_eq_zero.mp hb').resolve_left (sign_ne_zero _)⟩
        exact ⟨(orderAt_iff _ _ _).mpr fun p hp => (he p hp).1,
          (orderAt_iff _ _ _).mpr fun p hp => (he p hp).2⟩
    exact ⟨Subtype.ext (orderAt_zero fun k => (ho k).1),
      Subtype.ext (orderAt_zero fun k => (ho k).2)⟩
  · rintro ⟨hz, hw⟩ σ J _ _ _ φ
    have h1 {c : ℂ} (h2 : c = I ∨ c = -I) : anomalyAt φ B Y hG hc c L = 0 := by
      refine anomaly_zero (G := G.scale (pairingFactor h t r s c)) φ (presentBulk B _)
        (presentLine Y _ (lineFactor h t r s c)) (G.scale_compatible _ hG) hc hL
        ⟨Subtype.ext ((bulkEta_scaled hG h2 hd).trans ?_), (eta_scaled B Y hc h2).trans ?_⟩
      · rw [hz]
        exact smul_zero (pairingFactor h t r s c)
      · rw [hw]
        exact smul_zero ((-1 : ℂ) ^ (r+s) * (pairingFactor h t r s c * lineFactor h t r s c))
    rw [wickAnomaly_eq, h1 (.inl rfl), h1 (.inr rfl), smul_zero, smul_zero, add_zero]

end Consistency

section Classes

variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  (hG : G.fields.Compatible) (hc : 0 < r+s) (φ : TestField G.odd (h+r) (t+s) σ J)

/-- **The effective action** of the theory with the defect at the scale `L`, as a function of the
two couplings. -/
def coupledAction (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd P h t r) (L : ℝ) :
    Response σ R :=
  wickAction φ (Classical.choice (presentation_exists G P _ g))
    (Classical.choice (presentation_exists (labels G.odd h t r) P _ δ)) hG hc L

variable {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  {L : ℝ} (hL : 0 < L)

include hL in
/-- The effective action can be computed from any presentations of the couplings. -/
theorem coupledAction_eq : coupledAction hG hc φ g δ L = wickAction φ B Y hG hc L :=
  wickAction_independent φ _ B _ Y hG hc hL

include hL in
/-- **D3 for the theory with the defect.** The anomaly of the effective action is its variation
along the vector field, for all couplings: minus the coefficient of `θ` on the right. This is the
coefficient of `θ` on the left because the action is even, which is not a theorem here. -/
theorem wickAnomaly_variation : wickAnomaly φ B Y hG hc L =
    -(coeff P.parity).lTensor _ (coupledAction (P := P.extend) hG hc φ
      (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
      ((labels G.odd h t r).shiftCoupling P δ (defectEta hc g δ)) L) := by
  rw [defectEta_eq B Y hG hc]
  obtain ⟨Z⟩ := presentation_exists G P.extend _
    (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
  obtain ⟨W⟩ := presentation_exists (labels G.odd h t r) P.extend _
    ((labels G.odd h t r).shiftCoupling P δ (defectEtaOf B Y hc))
  have hm {c : ℂ} (h2 : c = I ∨ c = -I) :
      masterCoeff (h+r) (t+s) c • anomalyAt φ B Y hG hc c L =
        -(((1 - c) / 2) • (coeff P.parity).lTensor _ (actionAt φ Z W hG hc c L)) := by
    rw [anomalyAt_variation φ B Y hG hc hL Z W h2, smul_smul, masterCoeff_eq (square_root h2),
      neg_smul]
  rw [coupledAction_eq hG hc φ Z W hL, wickAnomaly_eq, wickAction_eq, hm (.inl rfl), hm (.inr rfl),
    map_add, map_smul, map_smul, neg_add, sub_neg_eq_add]

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
include hL in
/-- **D4 for the theory with the defect.** The anomaly of the effective action, computed from any
presentation, vanishes on all test fields at one scale if and only if both equations hold. -/
theorem wick_consistency :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J), wickAnomaly φ B Y hG hc L = 0) ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ defectEta hc g δ = 0 := by
  rw [defectEta_eq B Y hG hc]
  exact wickAnomaly_iff B Y hG hc hL

variable (g δ) in
/-- The two couplings define a perturbative theory: on all test fields there is one effective action
`W L` for each scale `L > 0`, which tends to the integral of the couplings as `L → 0`. For every
presentation of the couplings it is the limit of the regulated sums over the connected graphs, with
the signs of Wick's theorem and without counterterms, and the left side of the regulated master
equation tends to zero. -/
def IsTheory : Prop :=
  ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd (h+r) (t+s) σ J),
    ∃ W : ℝ → Response σ R, ∀ {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
      [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N),
      Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p (combined G P g δ φ))) ∧
      ∀ (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
        (b : ℕ), P.ideal ^ b = ⊥ → ∀ L : ℝ, 0 < L →
        Tendsto (fun ε => p (wickRegulated φ B Y b ε L)) (𝓝[>] 0) (𝓝 (p (W L))) ∧
        Tendsto (fun ε => p (wickRegulatedAnomaly φ B Y b ε L)) (𝓝[>] 0) (𝓝 0)

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **The HT existence theorem for a bulk theory with a linear defect without fields of its own**,
for a defect of any dimension. The bulk coupling `g` and the coupling `δ` on the defect define a
perturbative theory if and only if they are a zero of the vector field `(bulkEta, defectEta)`. -/
theorem isTheory_iff : IsTheory (P := P) g δ ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ defectEta hc g δ = 0 := by
  constructor
  · intro hW
    obtain ⟨B⟩ := presentation_exists G P _ g
    obtain ⟨Y⟩ := presentation_exists (labels G.odd h t r) P _ δ
    refine (wick_consistency hG hc B Y one_pos).mp fun φ => ?_
    obtain ⟨W, hW⟩ := hW φ
    by_contra hn
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
    exact hp (tendsto_nhds_unique (tendsto_wickAnomaly φ B Y hG hc p P.nil one_pos)
      ((hW p).2 B Y P.bound P.nil 1 one_pos).2)
  · intro he σ J _ _ _ φ
    refine ⟨coupledAction hG hc φ g δ, fun p => ⟨wickAction_small φ _ _ hG hc p, ?_⟩⟩
    intro B Y b hb L hL
    refine ⟨?_, ?_⟩
    · rw [coupledAction_eq hG hc φ B Y hL]
      exact tendsto_wickAction φ B Y hG hc p hb hL
    · have h0 := tendsto_wickAnomaly φ B Y hG hc p hb hL
      rwa [(wick_consistency hG hc B Y hL).mpr he φ, map_zero] at h0

end Classes

end HTProof.Pairing.Defect.Oriented
end

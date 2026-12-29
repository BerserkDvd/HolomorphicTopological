module

public import HTProof.Fields.IntrinsicWickTheory
public import HTProof.Fields.IntrinsicFiltration

/-!
# The effective action of a theory with a defect, with the signs of Wick's theorem

Layer D, for statement D8 of `SPEC.md`, section 7. The action is the sum over the connected graphs
with bulk vertices only, with defect vertices only and with both. Every graph has the sign of Wick's
theorem: `wickOrder` for the first two kinds and `mixedOrder` for the third. The anomaly, that is,
the left side of the master equation, is the sum over the same graphs of the terms with the heat
kernel on one edge and of the kinetic terms, with the signs `masterOrder` and `mixedMaster`.

The sums over the graphs with both kinds of vertices run over all tuples of `n` words of the two
couplings, with the factor `1/n!`, as in `SPEC.md`. In the formula of `SPEC.md` for the vector field
the bulk vertices come first, with the factor `1/(a! b!)`. That this is the same sum is proved in
`IntrinsicWeightOrdered.lean`.

The regulated sums converge without counterterms (`tendsto_wickAction`, `tendsto_wickAnomaly`), and
the action tends to the integral of the two couplings at small scales (`wickAction_small`). The
anomaly vanishes on all test fields at one scale if and only if both components of the vector field
vanish (`wickAnomaly_iff`). Here all couplings are given by presentations. The statements about the
couplings themselves are in `IntrinsicWickExistence.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Operator.PairingData Koszul Filter Topology OddExtension
open Graph.Defect.Intrinsic (Diagram Series)
open IntegralSum (value)
open Complex (I)
open scoped Classical

section Bulk

variable {ν R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {H T : ℕ} {P : Parameters R} (F : PairingData ν H T) (φ : TestField F.odd H T σ J)
  (f : F.SpaceAt P (H+T)) (hF : F.fields.Compatible) (hH : 0 < H+T) (L : ℝ)

/-- In odd dimension the rescaled pairing is the original one. -/
theorem scale_odd (hT : ¬Even (H+T)) (c : ℂ) : (F.scale (defectFactor H T c)).pair = F.pair := by
  funext i j
  change defectFactor H T c * _ = _
  rw [show defectFactor H T c = 1 from ite_eq_right hT, one_mul]

/-- The action of a theory without a defect in terms of the two rescaled theories. -/
theorem wickAction_split : F.wickAction φ P f hF hH L =
    ((1 - I) / 2) • (F.scale (defectFactor H T I)).effectiveAction φ P f
        (F.scale_compatible _ hF) hH L +
      ((1 + I) / 2) • (F.scale (defectFactor H T (-I))).effectiveAction φ P f
        (F.scale_compatible _ hF) hH L := by
  unfold PairingData.wickAction
  split_ifs with hT
  · rw [show defectFactor H T I = I from ite_eq_left hT,
      show defectFactor H T (-I) = -I from ite_eq_left hT]
  · have h1 (c : ℂ) : (F.scale (defectFactor H T c)).effectiveAction φ P f
        (F.scale_compatible _ hF) hH L = F.effectiveAction φ P f hF hH L :=
      effectiveAction_ext (F.scale _).parity F.parity (scale_odd F hT c) hH φ L _ _ f
    rw [h1, h1, ← add_smul, show (1 - I) / 2 + (1 + I) / 2 = 1 by ring, one_smul]

/-- The anomaly of a theory without a defect in terms of the two rescaled theories. -/
theorem wickDefect_split : F.wickDefect φ P f hF hH L =
    masterCoeff H T I • (F.scale (defectFactor H T I)).quantumDefect φ P f
        (F.scale_compatible _ hF) hH L +
      masterCoeff H T (-I) • (F.scale (defectFactor H T (-I))).quantumDefect φ P f
        (F.scale_compatible _ hF) hH L := by
  unfold PairingData.wickDefect masterCoeff
  split_ifs with hT
  · rw [show defectFactor H T I = I from ite_eq_left hT,
      show defectFactor H T (-I) = -I from ite_eq_left hT, neg_add, neg_smul, neg_smul,
      ← sub_eq_add_neg (1 : ℂ) I]
  · have h1 (c : ℂ) : (F.scale (defectFactor H T c)).quantumDefect φ P f
        (F.scale_compatible _ hF) hH L = F.quantumDefect φ P f hF hH L :=
      quantumDefect_ext (F.scale _).parity F.parity (scale_odd F hT c) hH φ L _ _ f
    rw [h1, h1, ← add_smul, show -((1 - I) / 2) + -((1 - -I) / 2) = -1 by ring, neg_one_smul]

end Bulk

variable {ι κ σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- The regulated sum over the connected graphs with fewer than `b` vertices, for times between `ε`
and `L`, with the signs of Wick's theorem. -/
def wickRegulated (b : ℕ) (ε L : ℝ) : Response σ R :=
  value (TestIntegral.regulated ε L) (G.weightedExpansion φ P.hbar B.word B.parity B.coeff
      (wickOrder (h+r+(t+s))) b) +
    value (TestIntegral.regulated ε L) ((theory G.odd A r).weightedExpansion (test G.odd A φ ψ)
      P.hbar Y.word Y.parity Y.coeff (wickOrder (h+t)) b) +
    (expansion φ ψ B Y (wickOrientation h t r s) b).atCutoff ε L

/-- The anomaly of the regulated sum, with the signs of Wick's theorem. -/
def wickRegulatedAnomaly (b : ℕ) (ε L : ℝ) : Response σ R :=
  value (TestIntegral.defect ε L) (G.weightedExpansion φ P.hbar B.word B.parity B.coeff
      (masterOrder (h+r+(t+s))) b) +
    value (TestIntegral.defect ε L) ((theory G.odd A r).weightedExpansion (test G.odd A φ ψ) P.hbar
      Y.word Y.parity Y.coeff (masterOrder (h+t)) b) +
    (expansion φ ψ B Y (masterOrientation h t r s) b).anomalyAt ε L

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

/-- **The effective action of the theory with the defect**, in terms of presentations. -/
def wickAction (L : ℝ) : Response σ R :=
  G.wickAction φ P g hG (dim_pos hc) L +
    (theory G.odd A r).wickAction (test G.odd A φ ψ) P δ (compatible G.odd A hA r) hd L +
    (expansion φ ψ B Y (wickOrientation h t r s) P.bound).effective L

/-- The anomaly of the effective action, in terms of presentations. -/
def wickAnomaly (L : ℝ) : Response σ R :=
  G.wickDefect φ P g hG (dim_pos hc) L +
    (theory G.odd A r).wickDefect (test G.odd A φ ψ) P δ (compatible G.odd A hA r) hd L +
    (expansion φ ψ B Y (masterOrientation h t r s) P.bound).anomaly L

section Limits

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

/-- D2: if the power `b` of the ideal of the parameters is zero, the regulated sums converge to the
action for `ε → 0`, without counterterms. -/
theorem tendsto_wickAction {b : ℕ} (hb : P.ideal ^ b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (wickRegulated φ ψ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (wickAction φ ψ B Y hG hA hd hc L))) := by
  have h1 := G.tendsto_wickAction φ P g hG (by omega) B.word B.parity B.coeff hb B.degree_eq
    B.mem B.homogeneous B.presents hL p
  have h2 := (theory G.odd A r).tendsto_wickAction (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
    hd Y.word Y.parity Y.coeff hb Y.degree_eq Y.mem Y.homogeneous Y.presents hL p
  simp only [wickRegulated, wickAction, map_add, independent φ ψ B Y _ hb P.nil]
  exact (h1.add h2).add ((expansion φ ψ B Y _ P.bound).limit p hc hL)

/-- D3: if the power `b` of the ideal of the parameters is zero, the anomalies of the regulated sums
converge to `wickAnomaly` for `ε → 0`. -/
theorem tendsto_wickAnomaly {b : ℕ} (hb : P.ideal ^ b = ⊥) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => p (wickRegulatedAnomaly φ ψ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (wickAnomaly φ ψ B Y hG hA hd hc L))) := by
  have h1 := G.tendsto_wickDefect φ P g hG (by omega) B.word B.parity B.coeff hb B.degree_eq
    B.mem B.homogeneous B.presents hL p
  have h2 := (theory G.odd A r).tendsto_wickDefect (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
    hd Y.word Y.parity Y.coeff hb Y.degree_eq Y.mem Y.homogeneous Y.presents hL p
  simp only [wickRegulatedAnomaly, wickAnomaly, map_add, independent φ ψ B Y _ hb P.nil]
  exact (h1.add h2).add ((expansion φ ψ B Y _ P.bound).anomaly_limit p hc hL)

/-- D2: at small scales the action tends to the integral of the two couplings. -/
theorem wickAction_small :
    Tendsto (fun L => p (wickAction φ ψ B Y hG hA hd hc L)) (𝓝[>] 0)
      (𝓝 (p (combined G A P g δ φ ψ))) := by
  have h1 := G.wickAction_small φ P g hG (by omega) p
  have h2 := (theory G.odd A r).wickAction_small (test G.odd A φ ψ) P δ (compatible G.odd A hA r)
    hd p
  have h3 := (expansion φ ψ B Y (wickOrientation h t r s) P.bound).small p hc
  simp only [wickAction, combined, integral, map_add]
  simpa only [add_zero] using (h1.add h2).add h3

end Limits

section Lines

variable (c : ℂ) (L : ℝ)

/-- The part of the action of a rescaled theory with vertices on the defect: the sum over the graphs
with defect vertices only and over those with both kinds of vertices. -/
def lineSum : Response σ R :=
  (theory (bulkAt G c).odd (defectAt A c) r).effectiveAction (test G.odd A φ ψ) P (lineAt c δ)
      (compatible _ _ (lineCompatibleAt c hA) r) hd L +
    (expansionAt φ ψ B Y (volumeOrientation h t r s) P.bound c).effective L

/-- The part of the anomaly of a rescaled theory with vertices on the defect: the sum over the
graphs with defect vertices only and over those with both kinds of vertices. -/
def lineAnomaly : Response σ R :=
  (theory (bulkAt G c).odd (defectAt A c) r).quantumDefect (test G.odd A φ ψ) P (lineAt c δ)
      (compatible _ _ (lineCompatibleAt c hA) r) hd L +
    (expansionAt φ ψ B Y (faceOrientation h t r s) P.bound c).anomaly L

/-- The pairing of the theory on the defect in the rescaled theory is multiplied by
`defectFactor`. -/
theorem line_pair : (theory (bulkAt G c).odd (defectAt A c) r).pair =
    ((theory G.odd A r).scale (defectFactor h t c)).pair :=
  congrArg PairingData.pair (theory_scale (r := r) G.odd A (defectFactor h t c))

variable {φ ψ} in
/-- The effective action of the theory on the defect in the rescaled theory is that of the theory
with the rescaled pairing. -/
theorem line_action :
    (theory (bulkAt G c).odd (defectAt A c) r).effectiveAction (test G.odd A φ ψ) P (lineAt c δ)
        (compatible _ _ (lineCompatibleAt c hA) r) hd L =
      ((theory G.odd A r).scale (defectFactor h t c)).effectiveAction (test G.odd A φ ψ) P δ
        ((theory G.odd A r).scale_compatible _ (compatible G.odd A hA r)) hd L :=
  effectiveAction_ext (theory (bulkAt G c).odd (defectAt A c) r).parity
    ((theory G.odd A r).scale _).parity (line_pair c) hd (test G.odd A φ ψ) L _ _ δ

variable {φ ψ} in
/-- The anomaly of the theory on the defect in the rescaled theory is that of the theory with the
rescaled pairing. -/
theorem line_defect :
    (theory (bulkAt G c).odd (defectAt A c) r).quantumDefect (test G.odd A φ ψ) P (lineAt c δ)
        (compatible _ _ (lineCompatibleAt c hA) r) hd L =
      ((theory G.odd A r).scale (defectFactor h t c)).quantumDefect (test G.odd A φ ψ) P δ
        ((theory G.odd A r).scale_compatible _ (compatible G.odd A hA r)) hd L :=
  quantumDefect_ext (theory (bulkAt G c).odd (defectAt A c) r).parity
    ((theory G.odd A r).scale _).parity (line_pair c) hd (test G.odd A φ ψ) L _ _ δ

/-- The action in terms of the two rescaled theories. -/
theorem wickAction_eq : wickAction φ ψ B Y hG hA hd hc L =
    G.wickAction φ P g hG (dim_pos hc) L +
      (((1 - I) / 2) • lineSum φ ψ B Y hA hd I L +
        ((1 + I) / 2) • lineSum φ ψ B Y hA hd (-I) L) := by
  have h1 : (theory G.odd A r).wickAction (test G.odd A φ ψ) P δ (compatible G.odd A hA r) hd L =
      ((1 - I) / 2) • (theory (bulkAt G I).odd (defectAt A I) r).effectiveAction (test G.odd A φ ψ)
          P (lineAt I δ) (compatible _ _ (lineCompatibleAt I hA) r) hd L +
        ((1 + I) / 2) • (theory (bulkAt G (-I)).odd (defectAt A (-I)) r).effectiveAction
          (test G.odd A φ ψ) P (lineAt (-I) δ) (compatible _ _ (lineCompatibleAt (-I) hA) r) hd
          L := by
    rw [line_action hA hd I L, line_action hA hd (-I) L]
    exact wickAction_split _ _ _ _ _ L
  have h2 : (expansion φ ψ B Y (wickOrientation h t r s) P.bound).effective L =
      ((1 - I) / 2) • (expansionAt φ ψ B Y (volumeOrientation h t r s) P.bound I).effective L +
        ((1 + I) / 2) •
          (expansionAt φ ψ B Y (volumeOrientation h t r s) P.bound (-I)).effective L := by
    rw [wick_expansion]
    unfold Series.effective
    rw [map_add, map_smul, map_smul]
  rw [wickAction, h1, h2, lineSum, lineSum, smul_add, smul_add, add_assoc, add_add_add_comm]

/-- The anomaly in terms of the two rescaled theories. -/
theorem wickAnomaly_eq : wickAnomaly φ ψ B Y hG hA hd hc L =
    G.wickDefect φ P g hG (dim_pos hc) L +
      (masterCoeff h t I • lineAnomaly φ ψ B Y hA hd I L +
        masterCoeff h t (-I) • lineAnomaly φ ψ B Y hA hd (-I) L) := by
  have h1 : (theory G.odd A r).wickDefect (test G.odd A φ ψ) P δ (compatible G.odd A hA r) hd L =
      masterCoeff h t I • (theory (bulkAt G I).odd (defectAt A I) r).quantumDefect
          (test G.odd A φ ψ) P (lineAt I δ) (compatible _ _ (lineCompatibleAt I hA) r) hd L +
        masterCoeff h t (-I) • (theory (bulkAt G (-I)).odd (defectAt A (-I)) r).quantumDefect
          (test G.odd A φ ψ) P (lineAt (-I) δ) (compatible _ _ (lineCompatibleAt (-I) hA) r) hd
          L := by
    rw [line_defect hA hd I L, line_defect hA hd (-I) L]
    exact wickDefect_split _ _ _ _ _ L
  have h2 : (expansion φ ψ B Y (masterOrientation h t r s) P.bound).anomaly L =
      masterCoeff h t I • (expansionAt φ ψ B Y (faceOrientation h t r s) P.bound I).anomaly L +
        masterCoeff h t (-I) •
          (expansionAt φ ψ B Y (faceOrientation h t r s) P.bound (-I)).anomaly L := by
    rw [master_expansion]
    unfold Series.anomaly
    rw [map_add, map_smul, map_smul]
  rw [wickAnomaly, h1, h2, lineAnomaly, lineAnomaly, smul_add, smul_add, add_assoc,
    add_add_add_comm]

/-- The part `lineAnomaly` of the anomaly of a rescaled theory is linear in the vector field of this
theory: it is the sum over the graphs in which one vertex carries the value of the vector field. -/
theorem lineAnomaly_slots (hL : 0 < L) : lineAnomaly φ ψ B Y hA hd c L =
    (theory (bulkAt G c).odd (defectAt A c) r).actionVariation (test G.odd A φ ψ) P (lineAt c δ)
        (compatible _ _ (lineCompatibleAt c hA) r) hd
        (defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
          (lineCompatibleAt c hA)) L +
      Volume.properValue (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
        (presentLine c Y) hc L hd hL
        ((bulkAt G c).eta (by omega) (compatibleAt c hG) P (couplingAt c g)).val
        (defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
          (lineCompatibleAt c hA)).val := by
  have h1 := Volume.anomaly_slots (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
    (presentLine c Y) hc L hd hL (compatibleAt c hG) (lineCompatibleAt c hA)
  unfold anomaly at h1
  rw [(bulkAt G c).ward_class φ P (couplingAt c g) (compatibleAt c hG) (by omega) L hL] at h1
  exact add_left_cancel ((add_assoc _ _ _).symm.trans (h1.trans (add_assoc _ _ _)))

end Lines

section Consistency

variable (L : ℝ) (hL : 0 < L)

/-- If eta of the bulk theory is zero, so is eta of the rescaled bulk theory. -/
theorem bulkAt_eta_zero {c : ℂ} (h2 : c ^ 2 = -1) (hd' : 0 < h+r+(t+s))
    (hz : bulkEta hG hd' g = 0) :
    (bulkAt G c).eta hd' (compatibleAt c hG) P (couplingAt c g) = 0 :=
  Subtype.ext ((bulkEta_scaled h2 hG hd' g).trans (by rw [hz]; exact smul_zero _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- If the vector field on the coupling of the defect is zero, so is that of the rescaled theory. -/
theorem defectAt_eta_zero {c : ℂ} (h2 : c = I ∨ c = -I) (hw : defectEtaOf B Y hA hd hc = 0) :
    defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
      (lineCompatibleAt c hA) = 0 :=
  Subtype.ext ((defectEta_scaled B Y hA hd hc h2).trans
    ((congrArg (fun x => defectFactor h t c • Subtype.val x) hw).trans
      (smul_zero (defectFactor h t c))))

include hL in
/-- At a zero of the vector field the anomaly of a rescaled theory vanishes. -/
theorem lineAnomaly_zero {c : ℂ} (h2 : c = I ∨ c = -I)
    (hz : bulkEta hG (dim_pos hc) g = 0) (hw : defectEtaOf B Y hA hd hc = 0) :
    lineAnomaly φ ψ B Y hA hd c L = 0 := by
  rw [lineAnomaly_slots φ ψ B Y hG hA hd hc c L hL,
    bulkAt_eta_zero hG (square_root h2) (dim_pos hc) hz,
    defectAt_eta_zero B Y hA hd hc h2 hw]
  refine (congrArg₂ (· + ·) (PairingData.actionVariation_zero _ _ _ _ _ _ _ hL) ?_).trans
    (add_zero 0)
  unfold Volume.properValue
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_zero, smul_zero]
  intro x _
  exact (congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero _)

section Leading

variable {m : ℕ} (hm : 0 < m) (p : Module.Dual ℂ R) (hp : ∀ x ∈ P.ideal ^ (m+1), p x = 0)

include hL hm hp in
/-- The leading part of the anomaly of a theory without a defect. If the coefficients of eta are in
the power `m > 0` of the ideal, the anomaly is modulo the next power the integral of eta, with the
sign `(-1)^d` for the dimension `d`. -/
theorem _root_.HTProof.Pairing.Operator.PairingData.wickDefect_mod {ν : Type} {H T : ℕ}
    (F : PairingData ν H T) (a : TestField F.odd H T σ J)
    (f : F.SpaceAt P (H+T)) (hF : F.fields.Compatible) (hH : 0 < H+T)
    (hz : Oriented.OrderAt P m (F.eta hH hF (P.withLoop (loopSign (H+T))) f).val) :
    parameterCoeff p (F.wickDefect a P f hF hH L) = (-1 : ℂ) ^ (H+T) • F.integratedClass a
      (parameterCoeff p (F.eta hH hF (P.withLoop (loopSign (H+T))) f).val) := by
  let z : F.SpaceAt P (H+T+1) := F.eta hH hF (P.withLoop (loopSign (H+T))) f
  have h1 (c : ℂ) : parameterCoeff p ((F.scale c).actionVariation a P f (F.scale_compatible c hF)
      hH z L) = F.integratedClass a (parameterCoeff p z.val) := by
    rw [parameterCoeff_map]
    exact congrArg (TensorProduct.rid ℂ (Grassmann σ)) ((F.scale c).actionVariation_mod a P f _ hH z
      L hL hm ⟨hz, z.prop.2⟩ p hp)
  have h2 : parameterCoeff p (F.actionVariation a P f hF hH z L) =
      F.integratedClass a (parameterCoeff p z.val) := by
    rw [parameterCoeff_map]
    exact congrArg (TensorProduct.rid ℂ (Grassmann σ)) (F.actionVariation_mod a P f _ hH z
      L hL hm ⟨hz, z.prop.2⟩ p hp)
  by_cases hT : Even (H+T)
  · rw [F.wickDefect_even a P f hF hH hL hT, map_add, map_smul, map_smul]
    refine (congrArg₂ (fun x y => ((1 - I) / 2) • x + ((1 + I) / 2) • y) (h1 I) (h1 (-I))).trans ?_
    rw [← add_smul, show (1 - I) / 2 + (1 + I) / 2 = 1 by ring, hT.neg_one_pow]
  · rw [F.wickDefect_odd a P f hF hH hL hT, map_neg, (Nat.not_even_iff_odd.mp hT).neg_one_pow,
      neg_one_smul]
    exact congrArg Neg.neg h2

include hL hm hp in
/-- The leading part of the anomaly of a rescaled theory. If the coefficients of the vector field
are in the power `m > 0` of the ideal, `lineAnomaly` is modulo the next power a multiple of the
integral of `defectEtaOf` over the defect. -/
theorem lineAnomaly_mod {c : ℂ} (h2 : c = I ∨ c = -I)
    (hz : Oriented.OrderAt P m (bulkEta hG (dim_pos hc) g).val)
    (hw : Oriented.OrderAt P m (defectEtaOf B Y hA hd hc).val) :
    parameterCoeff p (lineAnomaly φ ψ B Y hA hd c L) =
      defectFactor h t c •
        integral G.odd A φ ψ (parameterCoeff p (defectEtaOf B Y hA hd hc).val) := by
  let w := defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
    (lineCompatibleAt c hA)
  have hz' : Oriented.OrderAt P m ((bulkAt G c).eta (dim_pos hc)
      (compatibleAt c hG) P (couplingAt c g)).val :=
    Set.mem_of_eq_of_mem (bulkEta_scaled (square_root h2) hG _ g) (Submodule.smul_mem _ _ hz)
  have hw' : Oriented.OrderAt P m w.val :=
    Set.mem_of_eq_of_mem (defectEta_scaled B Y hA hd hc h2) (Submodule.smul_mem _ _ hw)
  have h3 : parameterCoeff p ((theory (bulkAt G c).odd (defectAt A c) r).actionVariation
      (test G.odd A φ ψ) P (lineAt c δ) (compatible _ _ (lineCompatibleAt c hA) r) hd w L) =
        integral G.odd A φ ψ (parameterCoeff p w.val) := by
    refine Eq.trans ?_ (parameterCoeff_map (integral G.odd A φ ψ) p w.val).symm
    exact congrArg (TensorProduct.rid ℂ (Grassmann σ))
      ((theory (bulkAt G c).odd (defectAt A c) r).actionVariation_mod (test G.odd A φ ψ) P
        (lineAt c δ) (compatible _ _ (lineCompatibleAt c hA) r) hd w L hL hm ⟨hw', w.prop.2⟩ p hp)
  have h4 := Volume.proper_deeper (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
    (presentLine c Y) hc L hd hL hm p hp hz' hw'
  have h5 : integral G.odd A φ ψ (parameterCoeff p w.val) = defectFactor h t c •
      integral G.odd A φ ψ (parameterCoeff p (defectEtaOf B Y hA hd hc).val) := by
    rw [← map_smul, ← map_smul (parameterCoeff p)]
    exact congrArg (fun x => integral G.odd A φ ψ (parameterCoeff p x))
      (defectEta_scaled B Y hA hd hc h2)
  rw [lineAnomaly_slots φ ψ B Y hG hA hd hc c L hL, map_add]
  exact (congrArg₂ (· + ·) (h3.trans h5) h4).trans (add_zero _)

include hL hm hp in
/-- The leading part of the anomaly. If the coefficients of the vector field are in the power
`m > 0` of the ideal, the anomaly is modulo the next power the sum of the integrals of the two
components over the bulk and over the defect, with the signs `(-1)^d` and `(-1)^p` for their
dimensions. -/
theorem wickAnomaly_mod
    (hz : Oriented.OrderAt P m (bulkEta hG (dim_pos hc) g).val)
    (hw : Oriented.OrderAt P m (defectEtaOf B Y hA hd hc).val) :
    parameterCoeff p (wickAnomaly φ ψ B Y hG hA hd hc L) =
      (-1 : ℂ) ^ (h+r+(t+s)) • G.integratedClass φ
          (parameterCoeff p (bulkEta hG (dim_pos hc) g).val) +
        (-1 : ℂ) ^ (h+t) •
          integral G.odd A φ ψ (parameterCoeff p (defectEtaOf B Y hA hd hc).val) := by
  have h1 := wickDefect_mod L hL hm p hp G φ g hG (dim_pos hc) hz
  have hs : masterCoeff h t I * defectFactor h t I + masterCoeff h t (-I) * defectFactor h t (-I) =
      (-1) ^ (h+t) := by
    unfold masterCoeff defectFactor
    by_cases hp : Even (h+t)
    · simp only [hp, ite_true, hp.neg_one_pow]
      linear_combination -Complex.I_sq
    · simp only [hp, ite_false, (Nat.not_even_iff_odd.mp hp).neg_one_pow]
      ring
  rw [wickAnomaly_eq, map_add, map_add, map_smul, map_smul,
    lineAnomaly_mod φ ψ B Y hG hA hd hc L hL hm p hp (Or.inl rfl) hz hw,
    lineAnomaly_mod φ ψ B Y hG hA hd hc L hL hm p hp (Or.inr rfl) hz hw, smul_smul, smul_smul,
    ← add_smul, hs]
  exact congrArg (· + _) h1

end Leading

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
include hL in
/-- **D4 with the signs of Wick's theorem.** The anomaly vanishes on all test fields at
one scale, or at every scale, if and only if the couplings are a zero of the vector field. -/
theorem wickAnomaly_iff :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      wickAnomaly φ ψ B Y hG hA hd hc L = 0) ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ defectEtaOf B Y hA hd hc = 0 := by
  constructor
  · intro h0
    let z := bulkEta hG (dim_pos hc) g
    let w := defectEtaOf B Y hA hd hc
    have ho (k : ℕ) : Oriented.OrderAt P (k+1) z.val ∧ Oriented.OrderAt P (k+1) w.val := by
      induction k with
      | zero =>
        rw [Nat.zero_add]
        unfold Oriented.OrderAt
        rw [Submodule.pow_one]
        exact ⟨z.prop.1, w.prop.1⟩
      | succ k ih =>
        have he (p : Module.Dual ℂ R) (hp : ∀ r ∈ P.ideal ^ (k+1+1), p r = 0) :
            parameterCoeff p z.val = 0 ∧ parameterCoeff p w.val = 0 := by
          have hs (j : ℕ) : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
          have ha {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
              (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
              G.integratedClass φ ((-1 : ℂ) ^ (h+r+(t+s)) • parameterCoeff p z.val) +
                integral G.odd A φ ψ ((-1 : ℂ) ^ (h+t) • parameterCoeff p w.val) = 0 := by
            rw [map_smul, map_smul]
            refine (wickAnomaly_mod φ ψ B Y hG hA hd hc L hL (Nat.succ_pos k) p hp ih.1
              ih.2).symm.trans ?_
            rw [h0 φ ψ, map_zero]
          have hb := separate G A hc _ _ (fun φ ψ => ha φ ψ)
          have hb' : (-1 : ℂ) ^ (h+t) • parameterCoeff p w.val = 0 := by
            refine faithful G.odd A s _ fun φ ψ => ?_
            have := ha φ ψ
            rwa [hb, map_zero, zero_add] at this
          exact ⟨(smul_eq_zero.mp hb).resolve_left (hs _),
            (smul_eq_zero.mp hb').resolve_left (hs _)⟩
        exact ⟨(Oriented.orderAt_iff _ _ _).mpr fun p hp => (he p hp).1,
          (Oriented.orderAt_iff _ _ _).mpr fun p hp => (he p hp).2⟩
    exact ⟨Subtype.ext (Oriented.orderAt_zero fun k => (ho k).1),
      Subtype.ext (Oriented.orderAt_zero fun k => (ho k).2)⟩
  · rintro ⟨hz, hw⟩ σ J _ _ _ φ ψ
    rw [wickAnomaly_eq, lineAnomaly_zero φ ψ B Y hG hA hd hc L hL (Or.inl rfl) hz hw,
      lineAnomaly_zero φ ψ B Y hG hA hd hc L hL (Or.inr rfl) hz hw, smul_zero, smul_zero, add_zero,
      add_zero]
    exact (G.wick_consistency P g hG (dim_pos hc) L hL).mp hz φ

end Consistency

end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.IntrinsicWickAction
public import HTProof.Fields.DeformationFlow

/-!
# The HT existence theorem for a bulk theory with a linear defect

Layer D, for statement D8 of `SPEC.md`, section 7. The bulk is `ℂ^(h+r) × ℝ^(t+s)` and the defect
`ℂ^h × ℝ^t`, with `h+t > 0` and `r+s > 0`. The bulk has a free HT theory, and the defect has one for
its own fields. The couplings are interactions with coefficients in the parameters. The bulk
coupling `g` is a polynomial in the bulk fields and their holomorphic derivatives, modulo total
derivatives and constants. The coupling `δ` on the defect is a polynomial in the fields of the
defect and in the restrictions of the bulk fields, with their normal derivatives, modulo total
derivatives along the defect and constants. All sums have the signs of Wick's theorem
(`IntrinsicWickAmplitude.lean`).

The vector field has two components. `bulkEta g` is eta of the bulk theory. `defectEta g δ` is eta
of the theory on the defect, with the loop parameter multiplied by `loopSign p`, plus `(-1)^p` times
the sum over the tight graphs with both kinds of vertices, with the sign `mixedMaster`. Here
`p = h+t`. The weight of such a graph is defined by the limit of its boundary terms at small scales.
It is the integral `I_Γ` of `SPEC.md` with the sign `σ(Γ)` (`IntrinsicWeightEta.lean`).

* `isTheory_iff`, the existence theorem: the two couplings define a perturbative theory (`IsTheory`)
  if and only if `bulkEta g = 0` and `defectEta g δ = 0`. For every pair of couplings the regulated
  sums have a limit without counterterms, the effective action, which tends to the integral of the
  couplings at small scales. The two equations are needed only for the master equation: the anomaly
  vanishes on all test fields if and only if they hold.
* `wickAnomaly_variation`: for all couplings the anomaly, the left side of the master equation, is
  minus the `θ`-coefficient on the right of the action at the couplings shifted by `θ` times the
  vector field. This is the coefficient on the left because the action is even, which is not a
  theorem here.
* `wick_consistency`: the anomaly at one scale already detects both equations.

The two equations can be checked on any presentations of the couplings (`defectEta_eq`). For `g = 0`
the second one is the eta equation of the theory on the defect (`defectEta_free`). All integrals
converge absolutely, for all graphs (`TestIntegral.integrable`, `Diagram.integrable`). The regulated
sums and their anomalies are sums of Feynman integrals (`Finite.regulated_sum` and
`Finite.anomaly_sum` in `DefectFeynmanSums.lean`).

The master equation is meant as a statement about sums over graphs. That the anomaly is the sum of
the operators `Q`, `ħΔ` and `½{ , }` applied to the action is not proved, as for the bulk theory
(`WickAction.lean`). The vector field squares to zero: this is `square_zero` in
`PlaneWaveSquare.lean`.

The proof writes the sums as combinations of sums with other signs, in two rescaled theories
(`IntrinsicWickTheory.lean`). These signs are chosen such that those of a graph `Γ`, of the graph
`Γ[C]` on a set `C` of vertices and of the contracted graph `Γ(C)` are compatible
(`IntrinsicVolumePhase.lean`). This is used in the proof of the Ward identity.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Operator.PairingData Koszul Filter Topology OddExtension
open Complex (I)
open scoped Classical

variable {ι κ : Type} {h t r s : ℕ} {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

section Descent

variable {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B B' : Presentation G P (h+r+(t+s)) g) (Y Y' : Presentation (theory G.odd A r) P (h+t) δ)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {L : ℝ} (hL : 0 < L)

include hc hL in
/-- The part of the action of a rescaled theory with vertices on the defect does not depend on the
presentations. -/
theorem lineSum_independent (c : ℂ) :
    lineSum φ ψ B Y hA hd c L = lineSum φ ψ B' Y' hA hd c L :=
  congrArg (_ + ·) (mixedVolumeDescends (G := bulkAt G c) (A := defectAt A c) (couplingAt c g)
    (lineAt c δ) hd hc φ ψ _ _ _ _ L hL)

include hL in
/-- The effective action does not depend on the presentations. -/
theorem wickAction_independent :
    wickAction φ ψ B Y hG hA hd hc L = wickAction φ ψ B' Y' hG hA hd hc L := by
  rw [wickAction_eq, wickAction_eq, lineSum_independent φ ψ B B' Y Y' hA hd hc hL,
    lineSum_independent φ ψ B B' Y Y' hA hd hc hL]

end Descent

section Variation

/-- The product of the factors of the bulk coupling and of the bulk pairing is the factor of the
pairing of the defect fields, times `(-1)^(r+s)`. -/
theorem factor_product (h t r s : ℕ) (c : ℂ) :
    bulkFactor h t r s c * couplingFactor h t r s c = (-1) ^ (r+s) * defectFactor h t c := by
  have hs : Even (h+r+(t+s)) ↔ (Even (h+t) ↔ Even (r+s)) := by
    rw [show h+r+(t+s) = h+t+(r+s) by omega, Nat.even_add]
  unfold bulkFactor couplingFactor defectFactor
  by_cases hp : Even (h+t) <;> by_cases hd : Even (h+r+(t+s)) <;>
    simp only [hp, hd, ite_true, ite_false, mul_one]
  · rw [((hs.mp hd).mp hp).neg_one_pow, one_mul]
  · have ho : Odd (r+s) := Nat.not_even_iff_odd.mp fun he => hd (hs.mpr ⟨fun _ => he, fun _ => hp⟩)
    rw [ho.neg_one_pow, mul_left_comm, ← pow_add,
      (show Odd ((h+r+(t+s)) / 2 + ((h+r+(t+s)) / 2 + 1)) from ⟨_, by ring⟩).neg_one_pow]
    ring
  · have ho : Odd (r+s) := Nat.not_even_iff_odd.mp fun he => hp ((hs.mp hd).mpr he)
    rw [ho.neg_one_pow, ← pow_add,
      (show Odd ((h+r+(t+s)) / 2 + 1 + (h+r+(t+s)) / 2) from ⟨_, by ring⟩).neg_one_pow]
  · have he : Even (r+s) := by
      by_contra hc
      exact hd (hs.mpr ⟨fun h => absurd h hp, fun h => absurd h hc⟩)
    rw [he.neg_one_pow]

variable {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  {L : ℝ} (hL : 0 < L)

/-- The contribution of the graphs with bulk and defect vertices to the variation of the action is
linear in the direction. -/
theorem properValue_smul (a : ℂ) (x : In G.odd (h+r) ⊗[ℂ] R) (d : Local G.odd A r ⊗[ℂ] R) :
    Volume.properValue φ ψ B Y hc L hd hL (a • x) (a • d) =
      a • Volume.properValue φ ψ B Y hc L hd hL x d := by
  unfold Volume.properValue
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans (congrArg (fun y : Response σ R => (Nat.factorial (i+1) : ℂ)⁻¹ • y) ?_)
    (smul_comm _ a _)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [map_smul, map_smul, smul_add]

/-- The shift of the rescaled bulk coupling along the rescaled direction is the rescaled shift. -/
theorem couplingAt_shift (c : ℂ) (z : G.SpaceAt P (h+r+(t+s)+1)) :
    (bulkAt G c).shiftCoupling P (couplingAt c g) (couplingFactor h t r s c • z) =
      couplingAt c (G.shiftCoupling P g z) := by
  refine Subtype.ext ?_
  change (base P.parity).toLinearMap.lTensor _ (couplingFactor h t r s c • g.val) +
    G.moveTheta P (couplingFactor h t r s c • z.val) = couplingFactor h t r s c •
      ((base P.parity).toLinearMap.lTensor _ g.val + G.moveTheta P z.val)
  rw [map_smul, map_smul, smul_add]

variable (Z : Presentation G P (h+r+(t+s)+1) (bulkEta hG (dim_pos hc) g))
  (W : Presentation (theory G.odd A r) P (h+t+1) (defectEtaOf B Y hA hd hc))

include hc hL in
/-- The part `lineAnomaly` of the anomaly of a rescaled theory is, up to a factor, the variation of
the part `lineSum` of its action along the vector field. -/
theorem lineAnomaly_variation (hZ : ∀ i, Z.coeff i ∈ P.ideal ^ 2)
    (hW : ∀ i, W.coeff i ∈ P.ideal ^ 2) {c : ℂ} (h2 : c = I ∨ c = -I) :
    lineAnomaly φ ψ B Y hA hd c L =
      ((-1 : ℂ) ^ (h+t+1) * defectFactor h t c) • (coeff P.parity).lTensor _
        (lineSum φ ψ (Oriented.shift B Z) (Oriented.shift Y W) hA hd c L) := by
  let z := bulkEta hG (dim_pos hc) g
  let w := defectEtaOf B Y hA hd hc
  let F := theory (bulkAt G c).odd (defectAt A c) r
  let w' : F.SpaceAt P (h+t+1) := w
  let u := couplingFactor h t r s c
  have hF : F.fields.Compatible := compatible _ _ (lineCompatibleAt c hA) r
  -- the pure part
  have h3 : F.actionVariation (test G.odd A φ ψ) P (lineAt c δ) hF hd
      (defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
        (lineCompatibleAt c hA)) L =
        ((-1 : ℂ) ^ (h+t+1) * defectFactor h t c) • (coeff P.parity).lTensor _
          (F.effectiveAction (test G.odd A φ ψ) P.extend
            (lineAt c ((theory G.odd A r).shiftCoupling P δ w)) hF hd L) := by
    refine (F.actionVariation_smul (test G.odd A φ ψ) P (lineAt c δ) hF hd w' _ hL
      (defectFactor h t c) (defectEta_scaled B Y hA hd hc h2)).trans ?_
    rw [mul_comm, mul_smul]
    rfl
  -- the presentations of the rescaled direction
  let Z' : Presentation (bulkAt G c) P (h+r+(t+s)+1) (u • z) :=
    scaled (F := G) (F' := bulkAt G c) u rfl Z
      ((G.present_smul _ _ _).trans (congrArg _ Z.presents))
  let W' : Presentation F P (h+t+1) w' :=
    scaled (F := theory G.odd A r) (F' := F) 1 rfl W
      ((congrArg ((theory G.odd A r).present W.word) (funext fun i => one_smul ℂ (W.coeff i))).trans
        W.presents)
  have h4 := Volume.proper_shift (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
    (presentLine c Y) hc L hd hL (compatibleAt c hG) (lineCompatibleAt c hA) Z' W'
    (fun i => by
      change u • Z.coeff i ∈ _
      rw [← algebraMap_smul R u, smul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hZ i))
    (fun i => by
      change (1 : ℂ) • W.coeff i ∈ _
      rw [one_smul]
      exact hW i)
  have h5 : (expansionAt φ ψ (Oriented.shift B Z) (Oriented.shift Y W) (volumeOrientation h t r s)
      P.extend.bound c).effective L = (expansion (G := bulkAt G c) (A := defectAt A c) φ ψ
        (Oriented.shift (presentBulk c B) Z') (Oriented.shift (presentLine c Y) W')
        (volumeOrientation h t r s) P.extend.bound).effective L :=
    mixedVolumeDescends (G := bulkAt G c) (A := defectAt A c)
      (couplingAt c (G.shiftCoupling P g z)) (lineAt c ((theory G.odd A r).shiftCoupling P δ w))
      hd hc φ ψ _ (Presentation.cast (couplingAt_shift c z) (Oriented.shift (presentBulk c B) Z')) _
      (Oriented.shift (presentLine c Y) W') L hL
  have hf := factor_product h t r s c
  have hs := negOne_sq (r+s)
  -- the mixed part
  have h6 : Volume.properValue (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
      (presentLine c Y) hc L hd hL
        ((bulkAt G c).eta (dim_pos hc) (compatibleAt c hG) P
          (couplingAt c g)).val
        (defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
          (lineCompatibleAt c hA)).val =
      ((-1 : ℂ) ^ (h+t+1) * defectFactor h t c) • (coeff P.parity).lTensor _
        ((expansionAt φ ψ (Oriented.shift B Z) (Oriented.shift Y W) (volumeOrientation h t r s)
          P.extend.bound c).effective L) := by
    have h7 : (defectMC (presentBulk c B) (presentLine c Y) (faceOrientation h t r s) hd hc
        (lineCompatibleAt c hA)).val =
          (bulkFactor h t r s c * u) • ((-1 : ℂ) ^ (r+s) • w'.val) := by
      refine (defectEta_scaled B Y hA hd hc h2).trans ?_
      rw [smul_smul, hf]
      refine congrArg (fun x : ℂ => x • w.val) ?_
      linear_combination -(defectFactor h t c) * hs
    have h8 : ((bulkAt G c).eta (dim_pos hc) (compatibleAt c hG) P
        (couplingAt c g)).val = (bulkFactor h t r s c * u) • (u • z).val := by
      refine (bulkEta_scaled (square_root h2) hG _ g).trans ?_
      change _ = (bulkFactor h t r s c * u) • u • z.val
      rw [smul_smul, pow_two, ← mul_assoc]
    rw [h7, h8, h5]
    refine (properValue_smul (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
      (presentLine c Y) hd hc hL _ _ _).trans ?_
    rw [← h4, smul_smul]
    refine congrArg (fun x : ℂ => x • _) ?_
    rw [hf, show h+r+(t+s)+1 = r+s+(h+t+1) by omega, pow_add]
    linear_combination ((-1 : ℂ) ^ (h+t+1) * defectFactor h t c) * hs
  rw [lineAnomaly_slots φ ψ B Y hG hA hd hc c L hL, lineSum, map_add, smul_add]
  exact congrArg₂ (· + ·) h3 h6

end Variation

section Classes

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

/-- **The vector field on the coupling of the defect.** -/
def defectEta (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r) :
    (theory G.odd A r).SpaceAt P (h+t+1) :=
  defectEtaOf (Classical.choice (presentation_exists G P _ g))
    (Classical.choice (presentation_exists (theory G.odd A r) P _ δ)) hA hd hc

variable {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)

/-- The vector field on the coupling of the defect can be computed from any presentations of the two
couplings. -/
theorem defectEta_eq : defectEta hA hd hc g δ = defectEtaOf B Y hA hd hc :=
  defectEta_independent _ _ hA hd hc B Y

omit hA hd hc in
/-- The coefficients of the first component of the vector field are in the square of the ideal of
the parameters. -/
theorem bulkEta_quadratic (hd' : 0 < h+r+(t+s)) (g : G.SpaceAt P (h+r+(t+s))) :
    (bulkEta hG hd' g).val ∈ couplings P.parity G.odd (h+r) (P.ideal ^ 2) (h+r+(t+s)+1) :=
  G.eta_quadratic hd' hG (P.withLoop (loopSign (h+r+(t+s)))) g

/-- The coefficients of the second component of the vector field are in the square of the ideal of
the parameters. -/
theorem defectEtaOf_quadratic : (defectEtaOf B Y hA hd hc).val ∈
    couplings P.parity (theory G.odd A r).odd h (P.ideal ^ 2) (h+t+1) :=
  Submodule.add_mem _ ((theory G.odd A r).eta_quadratic hd (compatible G.odd A hA r)
    (P.withLoop (loopSign (h+t))) δ) (Submodule.smul_mem _ _ (mixed_quadratic B Y _ hd hc))

variable {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

/-- **The effective action** of the theory with the defect at the scale `L`, as a function of the
two couplings. -/
def coupledAction (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r) (L : ℝ) : Response σ R :=
  wickAction φ ψ (Classical.choice (presentation_exists G P _ g))
    (Classical.choice (presentation_exists (theory G.odd A r) P _ δ)) hG hA hd hc L

variable {L : ℝ} (hL : 0 < L)

include hL in
/-- The effective action can be computed from any presentation of the two couplings. -/
theorem coupledAction_eq :
    coupledAction hG hA hd hc φ ψ g δ L = wickAction φ ψ B Y hG hA hd hc L :=
  wickAction_independent φ ψ _ B _ Y hG hA hd hc hL

include hL in
/-- **D3 for the theory with the defect.** The anomaly of the effective action is its variation
along the vector field, for all couplings: minus the coefficient of `θ` on the right. This is the
coefficient of `θ` on the left because the action is even, which is not a theorem here. -/
theorem wickAnomaly_variation : wickAnomaly φ ψ B Y hG hA hd hc L =
    -(coeff P.parity).lTensor _ (coupledAction (P := P.extend) hG hA hd hc φ ψ
      (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
      ((theory G.odd A r).shiftCoupling P δ (defectEta hA hd hc g δ)) L) := by
  obtain ⟨Z, hZ⟩ := Oriented.deep_presentation
    (bulkEta hG (dim_pos hc) g) (bulkEta_quadratic hG _ g)
  obtain ⟨W, hW⟩ := Oriented.deep_presentation (defectEtaOf B Y hA hd hc)
    (defectEtaOf_quadratic hA hd hc B Y)
  have hm (c : ℂ) (h2 : c = I ∨ c = -I) : masterCoeff h t c • lineAnomaly φ ψ B Y hA hd c L =
      -(((1 - c) / 2) • (coeff P.parity).lTensor _
        (lineSum φ ψ (Oriented.shift B Z) (Oriented.shift Y W) hA hd c L)) := by
    rw [lineAnomaly_variation φ ψ B Y hG hA hd hc hL Z W hZ hW h2, smul_smul,
      masterCoeff_eq (square_root h2), neg_smul]
  rw [defectEta_eq hA hd hc B Y, coupledAction_eq hG hA hd hc (Oriented.shift B Z)
    (Oriented.shift Y W) φ ψ hL, wickAnomaly_eq, wickAction_eq, hm I (Or.inl rfl),
    hm (-I) (Or.inr rfl), map_add, map_add, map_smul, map_smul, neg_add, neg_add, sub_neg_eq_add]
  exact congrArg (· + _) (G.wickDefect_variation φ P g hG (dim_pos hc) hL)

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
include hL in
/-- **D4 for the theory with the defect.** The anomaly of the effective action, computed from any
presentation, vanishes on all test fields at one scale if and only if both equations hold. -/
theorem wick_consistency :
    (∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      wickAnomaly φ ψ B Y hG hA hd hc L = 0) ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ defectEta hA hd hc g δ = 0 := by
  rw [defectEta_eq hA hd hc B Y]
  exact wickAnomaly_iff B Y hG hA hd hc L hL

variable (g δ) in
/-- The two couplings define a perturbative theory: on all test fields there is one effective action
`W L` for each scale `L > 0`, which tends to the integral of the couplings as `L → 0`. For every
presentation of the couplings it is the limit of the regulated sums over the connected graphs, with
the signs of Wick's theorem and without counterterms, and the left side of the regulated master
equation tends to zero. -/
def IsTheory : Prop :=
  ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
    ∃ W : ℝ → Response σ R, ∀ {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
      [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N),
      Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p (combined G A P g δ φ ψ))) ∧
      ∀ (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
        (b : ℕ), P.ideal ^ b = ⊥ → ∀ L : ℝ, 0 < L →
        Tendsto (fun ε => p (wickRegulated φ ψ B Y b ε L)) (𝓝[>] 0) (𝓝 (p (W L))) ∧
        Tendsto (fun ε => p (wickRegulatedAnomaly φ ψ B Y b ε L)) (𝓝[>] 0) (𝓝 0)

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **The HT existence theorem for a bulk theory with a linear defect.** The bulk coupling `g` and
the coupling `δ` on the defect define a perturbative theory if and only if they are a zero of the
vector field `(bulkEta, defectEta)`. -/
theorem isTheory_iff : IsTheory (P := P) g δ ↔
    bulkEta hG (dim_pos hc) g = 0 ∧ defectEta hA hd hc g δ = 0 := by
  constructor
  · intro hW
    obtain ⟨B⟩ := presentation_exists G P _ g
    obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
    refine (wick_consistency hG hA hd hc B Y one_pos).mp fun φ ψ => ?_
    obtain ⟨W, hW⟩ := hW φ ψ
    by_contra hn
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
    exact hp (tendsto_nhds_unique (tendsto_wickAnomaly φ ψ B Y hG hA hd hc p P.nil one_pos)
      ((hW p).2 B Y P.bound P.nil 1 one_pos).2)
  · intro he σ J _ _ _ φ ψ
    refine ⟨coupledAction hG hA hd hc φ ψ g δ,
      fun p => ⟨wickAction_small φ ψ _ _ hG hA hd hc p, ?_⟩⟩
    intro B Y b hb L hL
    refine ⟨?_, ?_⟩
    · rw [coupledAction_eq hG hA hd hc B Y φ ψ hL]
      exact tendsto_wickAction φ ψ B Y hG hA hd hc p hb hL
    · have h0 := tendsto_wickAnomaly φ ψ B Y hG hA hd hc p hb hL
      rwa [(wick_consistency hG hA hd hc B Y hL).mpr he φ ψ, map_zero] at h0

end Classes

section Special

variable (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)

/-- **A free bulk.** For `g = 0` the vector field on the coupling of the defect is eta of the theory
on the defect, with the loop parameter multiplied by `loopSign (h+t)`. For Laman graphs this factor
is the sign `χ` of `SPEC.md`, section 4.3, with `h+t` in place of the dimension of the bulk. -/
theorem defectEta_free : (defectEta hA hd hc (0 : G.SpaceAt P (h+r+(t+s))) δ).val =
    ((theory G.odd A r).eta hd (compatible G.odd A hA r) (P.withLoop (loopSign (h+t))) δ).val := by
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  rw [defectEta_eq hA hd hc (Presentation.zero G P) Y]
  change _ + (-1 : ℂ) ^ (h+t) • mixedEta _ _ _ hc = _
  rw [mixedEta_eq_zero _ _ _ hc (.inl (inferInstanceAs (IsEmpty Empty))), smul_zero, add_zero]

/-- **A trivial defect.** The coupling `0` on the defect is a zero, for every bulk coupling. -/
theorem defectEta_zero : defectEta hA hd hc g 0 = 0 := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  rw [defectEta_eq hA hd hc B (Presentation.zero _ P)]
  refine Subtype.ext ?_
  change _ + (-1 : ℂ) ^ (h+t) • mixedEta _ _ _ hc = 0
  rw [mixedEta_eq_zero _ _ _ hc (.inr (inferInstanceAs (IsEmpty Empty))), smul_zero, add_zero]
  exact congrArg Subtype.val (Deformation.eta_origin hd (compatible G.odd A hA r) _)

end Special

end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.IntrinsicWickExistence

/-!
# The derivative of the action in an odd direction

Layer D, for statement D8 of `SPEC.md`, section 7: a step for statement D1 with a defect. Let
`(g, δ)` be the couplings of a theory with a defect and let `(z, w)` be a pair of directions, with
the parity opposite to that of the couplings. For a new odd parameter `θ` the couplings
`(g + θz, δ + θw)` have an effective action at the scale `L`. `oddVariation` is the coefficient of
`θ` in this action, with `θ` on the right. For the values `z = bulkEta g` and `w = defectEta g δ` of
the vector field it is minus the anomaly (`wickAnomaly_variation`).

Two properties are proved for directions with coefficients in the square of the ideal, such as the
values of the vector field:

* `oddVariation_add`: the derivative is additive in `(z, w)`;
* `oddVariation_mod`: if the coefficients of `z` and `w` are in the power `m ≥ 2` of the ideal, then
  modulo the next power the derivative is the integral of `(-1)^(d+1) z` over the bulk plus the
  integral of `(-1)^(p+1) w` over the defect, where `d = h+r+(t+s)` and `p = h+t`. So the leading
  part does not depend on `L`. The signs come from moving `θ` to the right of the direction: `z` has
  the total parity `d+1` and `w` has the total parity `p+1`.

The derivative is a sum over connected graphs with one marked vertex. The marked vertex carries the
direction and the other vertices carry the couplings, so the sum is linear in the direction. The
graph with one vertex gives the integral of the direction. Every other graph has a coupling at some
vertex, which raises the power of the ideal by one.

In the proof the action, with the signs of Wick's theorem, is written as a combination of the
actions of two rescaled theories with other signs (`wickAction_eq`). For these the sums with a
marked vertex are known: `actionVariation` for the graphs with one kind of vertices and
`Volume.properValue` for the graphs with both kinds. The derivative is the same combination of these
sums (`oddVariation_eq`). The assumption on the square of the ideal is used only in the comparison
with `Volume.properValue`, which omits the graphs that vanish for such directions.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData Koszul OddExtension
open Defect.Intrinsic (defectFactor wickAction_split)
open Complex (I)
open scoped Classical

namespace Operator.PairingData

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {H T : ℕ} (F : PairingData ι H T) (φ : TestField F.odd H T σ J) (P : Parameters R)
  (f : F.SpaceAt P (H+T)) (hF : F.fields.Compatible) (hH : 0 < H+T)
  (z z' : F.SpaceAt P (H+T+1)) {L : ℝ}

/-- The coefficient of `θ`, with `θ` on the right. The sign comes from moving `θ` to the right of
the direction, whose total parity is `H+T+1`. -/
theorem coeff_effectiveAction (L : ℝ) :
    (coeff P.parity).lTensor _ (F.effectiveAction φ P.extend (F.shiftCoupling P f z) hF hH L) =
      (-1 : ℂ)^(H+T+1) • F.actionVariation φ P f hF hH z L := by
  rw [actionVariation, smul_smul, negOne_sq, one_smul]

/-- The variation of the action is additive in the direction. -/
theorem actionVariation_add (hL : 0 < L) : F.actionVariation φ P f hF hH (z+z') L =
    F.actionVariation φ P f hF hH z L + F.actionVariation φ P f hF hH z' L := by
  obtain ⟨X⟩ := Defect.presentation_exists F P _ f
  obtain ⟨Z⟩ := Defect.presentation_exists F P _ z
  obtain ⟨Z'⟩ := Defect.presentation_exists F P _ z'
  exact Defect.Intrinsic.variation_add φ X Z Z' hF hH hL

/-- The leading part of the variation is the integral of the direction. -/
theorem actionVariation_leading (hL : 0 < L) {m : ℕ} (hm : 0 < m) (p : Module.Dual ℂ R)
    (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) (hz : Defect.Oriented.OrderAt P m z.val) :
    parameterCoeff p (F.actionVariation φ P f hF hH z L) =
      F.integratedClass φ (parameterCoeff p z.val) := by
  rw [parameterCoeff_map]
  exact congrArg (TensorProduct.rid ℂ (Grassmann σ))
    (F.actionVariation_mod φ P f hF hH z L hL hm ⟨hz, z.prop.2⟩ p hp)

/-- The derivative of the action of a theory without a defect, with the signs of Wick's theorem: the
coefficient of `θ` on the right. -/
def wickOddVariation (L : ℝ) : Response σ R :=
  (coeff P.parity).lTensor _ (F.wickAction φ P.extend (F.shiftCoupling P f z) hF hH L)

/-- It is a combination of the variations of the actions of two rescaled theories. -/
theorem wickOddVariation_eq (L : ℝ) :
    F.wickOddVariation φ P f hF hH z L = (-1 : ℂ)^(H+T+1) •
      (((1 - I) / 2) • (F.scale (defectFactor H T I)).actionVariation φ P f
          (F.scale_compatible _ hF) hH z L +
        ((1 + I) / 2) • (F.scale (defectFactor H T (-I))).actionVariation φ P f
          (F.scale_compatible _ hF) hH z L) := by
  have h (κ : ℂ) : (coeff P.parity).lTensor _ ((F.scale κ).effectiveAction φ P.extend
      (F.shiftCoupling P f z) (F.scale_compatible κ hF) hH L) =
        (-1 : ℂ)^(H+T+1) • (F.scale κ).actionVariation φ P f (F.scale_compatible κ hF) hH z L :=
    (F.scale κ).coeff_effectiveAction φ P f (F.scale_compatible κ hF) hH z L
  rw [wickOddVariation, wickAction_split, map_add, map_smul, map_smul, h, h, smul_add,
    smul_comm _ ((1 - I) / 2), smul_comm _ ((1 + I) / 2)]

/-- The derivative of the action of a theory without a defect is additive in the direction. -/
theorem wickOddVariation_add (hL : 0 < L) : F.wickOddVariation φ P f hF hH (z+z') L =
    F.wickOddVariation φ P f hF hH z L + F.wickOddVariation φ P f hF hH z' L := by
  have h (κ : ℂ) : (F.scale κ).actionVariation φ P f (F.scale_compatible κ hF) hH (z+z') L =
      (F.scale κ).actionVariation φ P f (F.scale_compatible κ hF) hH z L +
        (F.scale κ).actionVariation φ P f (F.scale_compatible κ hF) hH z' L :=
    (F.scale κ).actionVariation_add φ P f (F.scale_compatible κ hF) hH z z' hL
  rw [wickOddVariation_eq, wickOddVariation_eq, wickOddVariation_eq, h, h, ← smul_add,
    smul_add ((1 - I) / 2), smul_add ((1 + I) / 2), add_add_add_comm]

/-- The leading part of the derivative of the action of a theory without a defect is the integral of
the direction, up to the sign for moving `θ` to the right. -/
theorem wickOddVariation_mod (hL : 0 < L) {m : ℕ} (hm : 0 < m) (p : Module.Dual ℂ R)
    (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) (hz : Defect.Oriented.OrderAt P m z.val) :
    parameterCoeff p (F.wickOddVariation φ P f hF hH z L) =
      (-1 : ℂ)^(H+T+1) • F.integratedClass φ (parameterCoeff p z.val) := by
  have h (κ : ℂ) : parameterCoeff p ((F.scale κ).actionVariation φ P f (F.scale_compatible κ hF)
      hH z L) = F.integratedClass φ (parameterCoeff p z.val) :=
    (F.scale κ).actionVariation_leading φ P f (F.scale_compatible κ hF) hH z hL hm p hp hz
  rw [wickOddVariation_eq, map_smul, map_add, map_smul, map_smul, h, h, ← add_smul,
    show (1 - I) / 2 + (1 + I) / 2 = 1 by ring, one_smul]

end Operator.PairingData

namespace Defect.Intrinsic

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

section Lines

variable {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) (c : ℂ)

/-- The direction on the defect in the rescaled theory. -/
abbrev directionAt (w : (theory G.odd A r).SpaceAt P (h+t+1)) :
    (theory (bulkAt G c).odd (defectAt A c) r).SpaceAt P (h+t+1) := w

/-- The sum over the graphs of a rescaled theory with vertices on the defect and with one marked
vertex, which carries the direction. The first term has the graphs with defect vertices only and the
second one the graphs with both kinds of vertices. -/
def lineVariation (z : G.SpaceAt P (h+r+(t+s)+1)) (w : (theory G.odd A r).SpaceAt P (h+t+1))
    {L : ℝ} (hL : 0 < L) : Response σ R :=
  (-1 : ℂ)^(h+t+1) • (theory (bulkAt G c).odd (defectAt A c) r).actionVariation
      (test G.odd A φ ψ) P (lineAt c δ) (compatible _ _ (lineCompatibleAt c hA) r) hd
      (directionAt c w) L +
    (-1 : ℂ)^(h+r+(t+s)+1) • Volume.properValue (G := bulkAt G c) (A := defectAt A c) φ ψ
      (presentBulk c B) (presentLine c Y) hc L hd hL
      (couplingFactor h t r s c • z).val ((-1 : ℂ)^(r+s) • w.val)

/-- The coefficient of `θ` in the part of the action of a rescaled theory with vertices on the
defect. -/
theorem lineSum_variation (hG : G.fields.Compatible) {z : G.SpaceAt P (h+r+(t+s)+1)}
    {w : (theory G.odd A r).SpaceAt P (h+t+1)} (Z : Presentation G P (h+r+(t+s)+1) z)
    (W : Presentation (theory G.odd A r) P (h+t+1) w) (hZ : ∀ i, Z.coeff i ∈ P.ideal^2)
    (hW : ∀ i, W.coeff i ∈ P.ideal^2) {L : ℝ} (hL : 0 < L) :
    (coeff P.parity).lTensor _
        (lineSum φ ψ (Oriented.shift B Z) (Oriented.shift Y W) hA hd c L) =
      lineVariation φ ψ B Y hA hd hc c z w hL := by
  let F := theory (bulkAt G c).odd (defectAt A c) r
  let w' : F.SpaceAt P (h+t+1) := w
  let u := couplingFactor h t r s c
  -- the graphs with defect vertices only
  have h1 : (coeff P.parity).lTensor _ (F.effectiveAction (test G.odd A φ ψ) P.extend
      (lineAt c ((theory G.odd A r).shiftCoupling P δ w))
      (compatible _ _ (lineCompatibleAt c hA) r) hd L) =
        (-1 : ℂ)^(h+t+1) • F.actionVariation (test G.odd A φ ψ) P (lineAt c δ)
          (compatible _ _ (lineCompatibleAt c hA) r) hd w' L :=
    F.coeff_effectiveAction (test G.odd A φ ψ) P (lineAt c δ) _ hd w' L
  -- the presentations of the rescaled direction
  let Z' : Presentation (bulkAt G c) P (h+r+(t+s)+1) (u • z) :=
    scaled (F := G) (F' := bulkAt G c) u rfl Z
      ((G.present_smul _ _ _).trans (congrArg _ Z.presents))
  let W' : Presentation F P (h+t+1) w' :=
    scaled (F := theory G.odd A r) (F' := F) 1 rfl W
      ((congrArg ((theory G.odd A r).present W.word) (funext fun i => one_smul ℂ (W.coeff i))).trans
        W.presents)
  -- the graphs with both kinds of vertices
  have h2 := Volume.proper_shift (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
    (presentLine c Y) hc L hd hL (compatibleAt c hG) (lineCompatibleAt c hA) Z' W'
    (fun i => by
      change u • Z.coeff i ∈ _
      rw [← algebraMap_smul R u, smul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hZ i))
    (fun i => by
      change (1 : ℂ) • W.coeff i ∈ _
      rw [one_smul]
      exact hW i)
  have h3 : (expansionAt φ ψ (Oriented.shift B Z) (Oriented.shift Y W) (volumeOrientation h t r s)
      P.extend.bound c).effective L = (expansion (G := bulkAt G c) (A := defectAt A c) φ ψ
        (Oriented.shift (presentBulk c B) Z') (Oriented.shift (presentLine c Y) W')
        (volumeOrientation h t r s) P.extend.bound).effective L :=
    mixedVolumeDescends (G := bulkAt G c) (A := defectAt A c)
      (couplingAt c (G.shiftCoupling P g z)) (lineAt c ((theory G.odd A r).shiftCoupling P δ w))
      hd hc φ ψ _ (Presentation.cast (couplingAt_shift c z) (Oriented.shift (presentBulk c B) Z')) _
      (Oriented.shift (presentLine c Y) W') L hL
  have h4 : (coeff P.parity).lTensor _ ((expansionAt φ ψ (Oriented.shift B Z) (Oriented.shift Y W)
      (volumeOrientation h t r s) P.extend.bound c).effective L) = (-1 : ℂ)^(h+r+(t+s)+1) •
        Volume.properValue (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
          (presentLine c Y) hc L hd hL (u • z).val ((-1 : ℂ)^(r+s) • w'.val) := by
    rw [h3, ← h2, smul_smul, negOne_sq, one_smul]
  rw [lineSum, map_add]
  exact congrArg₂ (· + ·) h1 h4

/-- The sum over the mixed graphs with one marked vertex is additive in the interactions at this
vertex. -/
theorem Volume.properValue_add {L : ℝ} (hL : 0 < L) (a a' : In G.odd (h+r) ⊗[ℂ] R)
    (d d' : Local G.odd A r ⊗[ℂ] R) :
    Volume.properValue φ ψ B Y hc L hd hL (a+a') (d+d') =
      Volume.properValue φ ψ B Y hc L hd hL a d + Volume.properValue φ ψ B Y hc L hd hL a' d' := by
  simp only [Volume.properValue, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => add_add_add_comm _ _ _ _)

/-- The sum over the graphs with a marked vertex and a vertex on the defect is additive in the
direction. -/
theorem lineVariation_add (z z' : G.SpaceAt P (h+r+(t+s)+1))
    (w w' : (theory G.odd A r).SpaceAt P (h+t+1)) {L : ℝ} (hL : 0 < L) :
    lineVariation φ ψ B Y hA hd hc c (z+z') (w+w') hL =
      lineVariation φ ψ B Y hA hd hc c z w hL + lineVariation φ ψ B Y hA hd hc c z' w' hL := by
  have h1 := (theory (bulkAt G c).odd (defectAt A c) r).actionVariation_add (test G.odd A φ ψ) P
    (lineAt c δ) (compatible _ _ (lineCompatibleAt c hA) r) hd (directionAt c w)
    (directionAt c w') hL
  have h2 := Volume.properValue_add (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
    (presentLine c Y) hd hc hL (couplingFactor h t r s c • z).val
    (couplingFactor h t r s c • z').val ((-1 : ℂ)^(r+s) • w.val) ((-1 : ℂ)^(r+s) • w'.val)
  have h3 : (couplingFactor h t r s c • (z+z')).val =
      (couplingFactor h t r s c • z).val + (couplingFactor h t r s c • z').val :=
    congrArg Subtype.val (smul_add _ z z')
  have h4 : (-1 : ℂ)^(r+s) • (w+w').val = (-1 : ℂ)^(r+s) • w.val + (-1 : ℂ)^(r+s) • w'.val :=
    smul_add _ w.val w'.val
  unfold lineVariation
  rw [h3, h4]
  refine (congrArg₂ (fun x y => (-1 : ℂ)^(h+t+1) • x + (-1 : ℂ)^(h+r+(t+s)+1) • y) h1 h2).trans ?_
  dsimp only
  rw [smul_add, smul_add, add_add_add_comm]

/-- The leading part comes from the graph with one vertex. -/
theorem lineVariation_mod (z : G.SpaceAt P (h+r+(t+s)+1))
    (w : (theory G.odd A r).SpaceAt P (h+t+1)) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 0 < m)
    (p : Module.Dual ℂ R) (hp : ∀ x ∈ P.ideal^(m+1), p x = 0)
    (hz : Oriented.OrderAt P m z.val) (hw : Oriented.OrderAt P m w.val) :
    parameterCoeff p (lineVariation φ ψ B Y hA hd hc c z w hL) =
      (-1 : ℂ)^(h+t+1) • integral G.odd A φ ψ (parameterCoeff p w.val) := by
  have h1 := (theory (bulkAt G c).odd (defectAt A c) r).actionVariation_leading (test G.odd A φ ψ) P
    (lineAt c δ) (compatible _ _ (lineCompatibleAt c hA) r) hd (directionAt c w) hL hm p hp hw
  have h2 := Volume.proper_deeper (G := bulkAt G c) (A := defectAt A c) φ ψ (presentBulk c B)
    (presentLine c Y) hc L hd hL hm p hp (a := (couplingFactor h t r s c • z).val)
    (d := (-1 : ℂ)^(r+s) • w.val) (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hw)
  rw [lineVariation, map_add, map_smul, map_smul]
  refine (congrArg₂ (fun x y => (-1 : ℂ)^(h+t+1) • x + (-1 : ℂ)^(h+r+(t+s)+1) • y) h1 h2).trans ?_
  dsimp only
  rw [smul_zero, add_zero]
  rfl

end Lines

section Variation

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)
  (z z' : G.SpaceAt P (h+r+(t+s)+1)) (w w' : (theory G.odd A r).SpaceAt P (h+t+1)) {L : ℝ}

/-- **The derivative of the action in an odd direction**: the coefficient of `θ` on the right. -/
def oddVariation (L : ℝ) : Response σ R :=
  (coeff P.parity).lTensor _ (coupledAction (P := P.extend) hG hA hd hc φ ψ
    (G.shiftCoupling P g z) ((theory G.odd A r).shiftCoupling P δ w) L)

variable {g δ z w} in
/-- The derivative as a sum over graphs which is linear in the direction. The couplings can be
presented in any way. -/
theorem oddVariation_eq (B : Presentation G P (h+r+(t+s)) g)
    (Y : Presentation (theory G.odd A r) P (h+t) δ) (hL : 0 < L)
    (hz : z.val ∈ couplings P.parity G.odd (h+r) (P.ideal^2) (h+r+(t+s)+1))
    (hw : w.val ∈ couplings P.parity (theory G.odd A r).odd h (P.ideal^2) (h+t+1)) :
    oddVariation hG hA hd hc φ ψ g δ z w L = G.wickOddVariation φ P g hG (dim_pos hc) z L +
      (((1 - I) / 2) • lineVariation φ ψ B Y hA hd hc I z w hL +
        ((1 + I) / 2) • lineVariation φ ψ B Y hA hd hc (-I) z w hL) := by
  obtain ⟨Z, hZ⟩ := Oriented.deep_presentation z hz
  obtain ⟨W, hW⟩ := Oriented.deep_presentation w hw
  rw [oddVariation, coupledAction_eq hG hA hd hc (Oriented.shift B Z) (Oriented.shift Y W) φ ψ hL,
    wickAction_eq, map_add, map_add, map_smul, map_smul,
    lineSum_variation φ ψ B Y hA hd hc I hG Z W hZ hW hL,
    lineSum_variation φ ψ B Y hA hd hc (-I) hG Z W hZ hW hL]
  rfl

/-- **The derivative is additive in the direction.** -/
theorem oddVariation_add (hL : 0 < L)
    (hz : z.val ∈ couplings P.parity G.odd (h+r) (P.ideal^2) (h+r+(t+s)+1))
    (hz' : z'.val ∈ couplings P.parity G.odd (h+r) (P.ideal^2) (h+r+(t+s)+1))
    (hw : w.val ∈ couplings P.parity (theory G.odd A r).odd h (P.ideal^2) (h+t+1))
    (hw' : w'.val ∈ couplings P.parity (theory G.odd A r).odd h (P.ideal^2) (h+t+1)) :
    oddVariation hG hA hd hc φ ψ g δ (z+z') (w+w') L =
      oddVariation hG hA hd hc φ ψ g δ z w L + oddVariation hG hA hd hc φ ψ g δ z' w' L := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  rw [oddVariation_eq hG hA hd hc φ ψ B Y hL hz hw, oddVariation_eq hG hA hd hc φ ψ B Y hL hz' hw',
    oddVariation_eq hG hA hd hc φ ψ B Y hL (Submodule.add_mem _ hz hz')
      (Submodule.add_mem _ hw hw'), G.wickOddVariation_add φ P g hG (dim_pos hc) z z' hL,
    lineVariation_add, lineVariation_add, smul_add, smul_add,
    add_add_add_comm (((1 - I) / 2) • lineVariation φ ψ B Y hA hd hc I z w hL)]
  exact add_add_add_comm _ _ _ _

/-- **The leading part of the derivative is the integral of the direction.** The functional `p` of
the parameters vanishes on the next power of the ideal. -/
theorem oddVariation_mod (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m) (p : Module.Dual ℂ R)
    (hp : ∀ x ∈ P.ideal^(m+1), p x = 0)
    (hz : Oriented.OrderAt P m z.val) (hw : Oriented.OrderAt P m w.val) :
    parameterCoeff p (oddVariation hG hA hd hc φ ψ g δ z w L) =
      (-1 : ℂ)^(h+r+(t+s)+1) • G.integratedClass φ (parameterCoeff p z.val) +
        (-1 : ℂ)^(h+t+1) • integral G.odd A φ ψ (parameterCoeff p w.val) := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  have hm' : 0 < m := by omega
  rw [oddVariation_eq hG hA hd hc φ ψ B Y hL
      (couplings_mono _ _ _ _ (Ideal.pow_le_pow_right hm) ⟨hz, z.prop.2⟩)
      (couplings_mono _ _ _ _ (Ideal.pow_le_pow_right hm) ⟨hw, w.prop.2⟩),
    map_add, map_add, map_smul, map_smul,
    lineVariation_mod φ ψ B Y hA hd hc I z w hL hm' p hp hz hw,
    lineVariation_mod φ ψ B Y hA hd hc (-I) z w hL hm' p hp hz hw,
    G.wickOddVariation_mod φ P g hG (dim_pos hc) z hL hm' p hp hz, ← add_smul,
    show (1 - I) / 2 + (1 + I) / 2 = 1 by ring, one_smul]

end Variation

end Defect.Intrinsic
end HTProof.Pairing
end

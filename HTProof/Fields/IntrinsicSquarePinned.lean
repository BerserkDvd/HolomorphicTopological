module

public import HTProof.Fields.IntrinsicVariedKinetic
public import HTProof.Fields.IntrinsicWickNatural
public import HTProof.Fields.IntrinsicOddVariation
public import HTProof.Fields.PinnedSupport
public import HTProof.Fields.PinnedEta

/-!
# The vector field squares to zero at pinned couplings

Layer D, for statement D8 of `SPEC.md`, section 7 (its part D1, that the vector field squares to
zero). Let `(g, δ)` be couplings of a theory with a linear defect, and suppose that every word of a
presentation contains a letter which is not paired, for example a background field (`Pinned`,
`PinnedLine`). Then the vector field `V = (bulkEta, defectEta)` squares to zero at `(g, δ)`: the
`θ`-coefficient of its value at the shifted couplings `(g, δ) + θ V(g, δ)` is zero
(`square_pinned`). The general case follows from this one (`PlaneWaveSquare.lean`).

The proof uses the Ward identity twice, on the shifted couplings and with a varied test field.

1. The anomaly at the scale `L` is the sum of the terms with the heat kernel `K_L` on one edge minus
   the kinetic terms (`wickAnomaly_split`). The kinetic terms are minus the first variation of the
   action under `φ ↦ φ + θ' dφ` (`wickKinetic_eq`). By the Ward identity the `θ`-coefficient of this
   variation at the shifted couplings is, up to a sign, the variation of the anomaly at `(g, δ)`.
   There the kinetic terms drop out because `d² = 0` (`wickKinetic_varied`).
2. So the `θ`-coefficient of the anomaly at the shifted couplings is a combination of terms with
   `K_L` on one edge. If the couplings are pinned, so are the shifted ones (`eta_pinned`). Then
   every test form has compact support in the positions of all vertices, and these terms tend to
   zero for `L → ∞` (`shifted_large`).
3. By the Ward identity at the shifted couplings the same coefficient is, up to a sign, the
   variation of the action along `V` twice, which is zero (`oddVariation_twice`), plus its variation
   along the square of `V`. If the square has coefficients in the power `m` of the ideal, the latter
   is, modulo the next power and up to signs, the integral of the square. So it does not depend on
   `L` (`shifted_leading`), and it is zero by step 2. Hence the square has coefficients in the power
   `m+1`. By induction it is zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing
open Operator TensorProduct Operator.PairingData Koszul OddExtension Filter Topology
open Quantum (Change transport)
open Defect.Oriented (OrderAt orderAt_iff orderAt_zero)
open scoped Classical

section General
variable {R M : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M] {P : Parameters R}

/-- The functional `p` of the parameters, applied to the coefficient of `θ`, is a functional of the
parameters with `θ`. -/
theorem parameterCoeff_coeff (p : Module.Dual ℂ R) (x : M ⊗[ℂ] Ext P.parity) :
    parameterCoeff p ((coeff P.parity).lTensor M x) =
      parameterCoeff (p.comp (coeff P.parity)) x := by
  rw [parameterCoeff, parameterCoeff, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := p.lTensor M), ← LinearMap.lTensor_comp]

/-- Let the functional `p` of the parameters vanish on the power `m` of the ideal. Then the
functional which maps an element of `P.extend` to the value of `p` at its coefficient of `θ`
vanishes on the power `m+1` of the ideal of `P.extend`. This ideal contains `θ`. -/
theorem vanish_extend (p : Module.Dual ℂ R) {m : ℕ} (hp : ∀ x ∈ P.ideal^m, p x = 0) :
    ∀ x ∈ P.extend.ideal^(m+1), (p.comp (coeff P.parity)) x = 0 := fun x hx =>
  hp _ (ideal_power P.parity P.ideal P.invol P.graded P.stable m x hx).2

/-- If the coefficients over `P.extend` are in the power `m+1` of the ideal, the coefficient of `θ`
has its coefficients in the power `m` of the ideal of `P`. -/
theorem coeff_order {x : M ⊗[ℂ] Ext P.parity} {m : ℕ} (hx : OrderAt P.extend (m+1) x) :
    OrderAt P m ((coeff P.parity).lTensor M x) :=
  (orderAt_iff P m _).mpr fun p hp => (parameterCoeff_coeff p x).trans
    ((orderAt_iff P.extend (m+1) x).mp hx _ (vanish_extend p hp))

/-- An element of the power `m` of the ideal of `P` is in the power `m` of the ideal of
`P.extend`. -/
theorem base_mem {m : ℕ} {x : R} (hx : x ∈ P.ideal^m) : base P.parity x ∈ P.extend.ideal^m := by
  induction m generalizing x with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | succ m ih =>
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul]
      refine Ideal.mul_mem_mul (ih ha) ?_
      change body P.parity (base P.parity b) ∈ P.ideal
      rwa [body_base]
    · rw [map_add]
      exact add_mem ha hb

/-- If `x` is in the power `m` of the ideal of `P`, its product with `θ` is in the power `m+1` of
the ideal of `P.extend`. -/
theorem mark_mem {m : ℕ} {x : R} (hx : x ∈ P.ideal^m) :
    mark P.parity x ∈ P.extend.ideal^(m+1) := by
  rw [Submodule.pow_succ]
  refine Ideal.mul_mem_mul (base_mem hx) ?_
  change body P.parity (gen P.parity) ∈ P.ideal
  rw [← pair_gen, body_pair]
  exact zero_mem _

/-- Coefficients in the power `m` of the ideal of `P` are in the power `m` of the ideal of
`P.extend`. -/
theorem base_order {x : M ⊗[ℂ] R} {m : ℕ} (hx : OrderAt P m x) :
    OrderAt P.extend m ((base P.parity).toLinearMap.lTensor M x) := by
  refine (orderAt_iff P.extend m _).mpr fun p hp => ?_
  have h1 := (orderAt_iff P m x).mp hx (p.comp (base P.parity).toLinearMap) fun y hy =>
    hp _ (base_mem hy)
  rw [parameterCoeff, LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply] at h1
  exact h1

/-- If the coefficients of `x` are in the power `m` of the ideal of `P`, those of its product with
`θ` are in the power `m+1` of the ideal of `P.extend`. -/
theorem mark_order {x : M ⊗[ℂ] R} {m : ℕ} (hx : OrderAt P m x) :
    OrderAt P.extend (m+1) ((mark P.parity).lTensor M x) := by
  refine (orderAt_iff P.extend (m+1) _).mpr fun p hp => ?_
  have h1 := (orderAt_iff P m x).mp hx (p.comp (mark P.parity)) fun y hy => hp _ (mark_mem hy)
  rw [parameterCoeff, LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply] at h1
  exact h1

/-- The coupling `x` shifted by `θ` times the direction `z`, as the sum of the parts without and
with `θ`. In the second part `θ` is moved to the right, which gives a sign. -/
theorem shiftCoupling_split {ι : Type} {H T : ℕ} (F : PairingData ι H T) (x : F.SpaceAt P (H+T))
    (z : F.SpaceAt P (H+T+1)) : (F.shiftCoupling P x z).val =
      (base P.parity).toLinearMap.lTensor _ x.val +
        (-1 : ℂ)^(H+T+1) • (mark P.parity).lTensor _ z.val := by
  simp only [shiftCoupling, moveTheta_val]

/-- If the coefficients of a direction are in the square of the ideal of `P`, they are also in the
square of the ideal of `P.extend`. -/
theorem over_quadratic {ι : Type} {H T d : ℕ} (F : PairingData ι H T) {z : F.SpaceAt P d}
    (hz : z.val ∈ couplings P.parity F.odd H (P.ideal^2) d) :
    (F.over z).val ∈ couplings P.extend.parity F.odd H (P.extend.ideal^2) d :=
  ⟨base_order (P := P) hz.1, (F.over z).prop.2⟩

/-- For `θ = 0` the shifted coupling is `x`. -/
theorem forget_shiftCoupling {ι : Type} {H T : ℕ} (F : PairingData ι H T) (x : F.SpaceAt P (H+T))
    (z : F.SpaceAt P (H+T+1)) : transport F (Change.forget P) (F.shiftCoupling P x z) = x := by
  apply Subtype.ext
  change (body P.parity).lTensor _ (F.shiftCoupling P x z).val = _
  rw [shiftCoupling_split, ← map_smul, ← F.over_val x, reduce_perturbation]

/-- Two shifts along the direction `z`, with two odd parameters `θ` and `θ'`, are one shift with the
parameter `θ + θ'`. -/
theorem shift_shift {ι : Type} {H T : ℕ} (F : PairingData ι H T) (x : F.SpaceAt P (H+T))
    (z : F.SpaceAt P (H+T+1)) : F.shiftCoupling P.extend (F.shiftCoupling P x z) (F.over z) =
      transport F (Change.diagonal P) (F.shiftCoupling P x z) := by
  apply Subtype.ext
  change _ = (Change.diagonal P).alg.toLinearMap.lTensor _ (F.shiftCoupling P x z).val
  rw [shiftCoupling_split, F.over_val, shiftCoupling_split, map_add, map_add, map_smul, map_smul,
    Quantum.diagonal_base_tensor, Quantum.diagonal_mark_tensor, smul_add, add_assoc]

end General

namespace Defect.Intrinsic
variable {ι κ R : Type} [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)

/-- The bulk coupling `g + θ η(g)`, shifted along the vector field. -/
def flowBulk : G.SpaceAt P.extend (h+r+(t+s)) := G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)

/-- The coupling `δ + θ η_Y(g, δ)` on the defect, shifted along the vector field. -/
def flowLine : Coupling G.odd A P.extend r :=
  (theory G.odd A r).shiftCoupling P δ (defectEta hA hd hc g δ)

/-- The coefficients of the second component of the vector field are in the square of the ideal of
the parameters. -/
theorem defectEta_quadratic : (defectEta hA hd hc g δ).val ∈
    couplings P.parity (theory G.odd A r).odd h (P.ideal ^ 2) (h+t+1) := by
  rw [defectEta]
  exact defectEtaOf_quadratic hA hd hc _ _

/-- The coefficient of `θ` in `η(g + θ η(g))`, the first component of the square of the vector
field. -/
def squareBulk : In G.odd (h+r) ⊗[ℂ] R :=
  (coeff P.parity).lTensor _ (bulkEta hG (dim_pos hc) (flowBulk hG hc g)).val

/-- The coefficient of `θ` in `η_Y(g + θ η(g), δ + θ η_Y(g, δ))`, the second component of the square
of the vector field. -/
def squareLine : Local G.odd A r ⊗[ℂ] R :=
  (coeff P.parity).lTensor _ (defectEta hA hd hc (flowBulk hG hc g) (flowLine hA hd hc g δ)).val

variable {g δ} {B : Presentation G P (h+r+(t+s)) g} {Y : Presentation (theory G.odd A r) P (h+t) δ}

/-- **The `θ`-coefficient of the anomaly of the shifted couplings tends to zero at large scales**,
if the couplings and the shifted couplings are pinned. -/
theorem shifted_large (hB : Pinned B) (hY : PinnedLine Y)
    {B' : Presentation G P.extend (h+r+(t+s)) (flowBulk hG hc g)} (hB' : Pinned B')
    {Y' : Presentation (theory G.odd A r) P.extend (h+t) (flowLine hA hd hc g δ)}
    (hY' : PinnedLine Y') {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (p : Module.Dual ℂ (Response σ R)) :
    Tendsto (fun L => p ((coeff P.parity).lTensor _ (wickAnomaly φ ψ B' Y' hG hA hd hc L)))
      atTop (𝓝 0) := by
  have h1 := wickUpper_large hd hc hB' hY' φ ψ P.extend.bound (p.comp ((coeff P.parity).lTensor _))
  have h2 := wickUpper_large hd hc hB hY (varyBulk φ) (varyLine r s ψ) P.bound
    (p.comp (firstPart σ R))
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [wickAnomaly_split φ ψ B' Y' hG hA hd hc P.extend.nil hL,
    wickKinetic_eq hG hA hd hc φ ψ B' Y' P.extend.nil hL, sub_neg_eq_add, map_add, map_add,
    coeff_rTensor,
    ← coupledAction_eq hG hA hd hc B' Y' (varyBulk φ) (varyLine r s ψ) hL]
  have h4 := wickAnomaly_variation hG hA hd hc B Y (varyBulk φ) (varyLine r s ψ) hL
  have h5 : firstPart σ R (wickAnomaly (varyBulk φ) (varyLine r s ψ) B Y hG hA hd hc L) =
      firstPart σ R (wickUpper (varyBulk φ) (varyLine r s ψ) B Y P.bound L) := by
    rw [wickAnomaly_split _ _ B Y hG hA hd hc P.nil hL, map_sub,
      wickKinetic_varied φ ψ B Y hd hc P.bound hL, sub_zero]
  rw [h4, map_neg] at h5
  have h6 : firstPart σ R ((coeff P.parity).lTensor _ (coupledAction (P := P.extend) hG hA hd hc
      (varyBulk φ) (varyLine r s ψ) (flowBulk hG hc g) (flowLine hA hd hc g δ) L)) =
        -firstPart σ R (wickUpper (varyBulk φ) (varyLine r s ψ) B Y P.bound L) :=
    neg_eq_iff_eq_neg.mp h5
  rw [h6, map_neg, ← sub_eq_add_neg]
  rfl

/-- The vector field at the shifted couplings is its value at `(g, δ)` plus its square times `θ`.
This is the component in the bulk. -/
theorem flow_split_bulk : (bulkEta hG (dim_pos hc) (flowBulk hG hc g)).val =
    (G.over (bulkEta hG (dim_pos hc) g)).val + (mark P.parity).lTensor _ (squareBulk hG hc g) := by
  have h1 := bulkEta_natural hG hc (Change.forget P) (flowBulk hG hc g)
  rw [flowBulk, forget_shiftCoupling] at h1
  refine (split_tensor P.parity _).symm.trans ?_
  rw [G.over_val, ← h1]
  rfl

/-- The same for the component on the defect. -/
theorem flow_split_line : (defectEta hA hd hc (flowBulk hG hc g) (flowLine hA hd hc g δ)).val =
    ((theory G.odd A r).over (defectEta hA hd hc g δ)).val +
      (mark P.parity).lTensor _ (squareLine hG hA hd hc g δ) := by
  have h1 := defectEta_natural hA hd hc (Change.forget P) (flowBulk hG hc g) (flowLine hA hd hc g δ)
  rw [flowBulk, flowLine, forget_shiftCoupling, forget_shiftCoupling] at h1
  refine (split_tensor P.parity _).symm.trans ?_
  rw [(theory G.odd A r).over_val, ← h1]
  rfl

/-- The derivative of the action twice along the same odd direction is zero. -/
theorem oddVariation_twice {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (z : G.SpaceAt P (h+r+(t+s)+1)) (w : (theory G.odd A r).SpaceAt P (h+t+1)) {L : ℝ}
    (hL : 0 < L) :
    (coeff P.parity).lTensor _ (oddVariation (P := P.extend) hG hA hd hc φ ψ
      (G.shiftCoupling P g z) ((theory G.odd A r).shiftCoupling P δ w) (G.over z)
        ((theory G.odd A r).over w) L) = 0 := by
  rw [oddVariation, shift_shift, shift_shift,
    ← coupledAction_natural hG hA hd hc φ ψ (Change.diagonal P) _ _ hL]
  generalize coupledAction (P := P.extend) hG hA hd hc φ ψ _ _ L = x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    exact (congrArg (a ⊗ₜ[ℂ] ·) (Change.no_mixed P b)).trans (tmul_zero _ _)
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, zero_add]

/-- **The leading part of the anomaly of the shifted couplings.** Let the square of the vector field
have coefficients in the power `m ≥ 1` of the ideal. Modulo the next power the `θ`-coefficient of
the anomaly is the integral of this square over the bulk and over the defect, with the signs
`(-1)^d` and `(-1)^p` for their dimensions `d` and `p`. It does not depend on the scale. -/
theorem shifted_leading {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
    (B' : Presentation G P.extend (h+r+(t+s)) (flowBulk hG hc g))
    (Y' : Presentation (theory G.odd A r) P.extend (h+t) (flowLine hA hd hc g δ))
    {m : ℕ} (hm : 1 ≤ m) (h1 : OrderAt P m (squareBulk hG hc g))
    (h2 : OrderAt P m (squareLine hG hA hd hc g δ)) (p : Module.Dual ℂ R)
    (hp : ∀ x ∈ P.ideal^(m+1), p x = 0) {L : ℝ} (hL : 0 < L) :
    parameterCoeff p ((coeff P.parity).lTensor _ (wickAnomaly φ ψ B' Y' hG hA hd hc L)) =
      (-1 : ℂ)^(h+r+(t+s)) • G.integratedClass φ (parameterCoeff p (squareBulk hG hc g)) +
        (-1 : ℂ)^(h+t) • integral G.odd A φ ψ
          (parameterCoeff p (squareLine hG hA hd hc g δ)) := by
  let z := bulkEta hG (dim_pos hc) g
  let w := defectEta hA hd hc g δ
  let z' := bulkEta hG (dim_pos hc) (flowBulk hG hc g)
  let w' := defectEta hA hd hc (flowBulk hG hc g) (flowLine hA hd hc g δ)
  have hz : (z' - G.over z).val = (mark P.parity).lTensor _ (squareBulk hG hc g) := by
    change z'.val - (G.over z).val = _
    rw [show z'.val = _ from flow_split_bulk hG hc, add_sub_cancel_left]
  have hw : (w' - (theory G.odd A r).over w).val =
      (mark P.parity).lTensor _ (squareLine hG hA hd hc g δ) := by
    change w'.val - ((theory G.odd A r).over w).val = _
    rw [show w'.val = _ from flow_split_line hG hA hd hc, add_sub_cancel_left]
  have h3 := wickAnomaly_variation hG hA hd hc B' Y' φ ψ hL
  have h4 := oddVariation_add (P := P.extend) hG hA hd hc φ ψ (flowBulk hG hc g)
    (flowLine hA hd hc g δ) (G.over z) (z' - G.over z) ((theory G.odd A r).over w)
    (w' - (theory G.odd A r).over w) hL
    (over_quadratic G (bulkEta_quadratic hG _ g))
    (Submodule.sub_mem _ (bulkEta_quadratic hG _ _) (over_quadratic G (bulkEta_quadratic hG _ g)))
    (over_quadratic _ (defectEta_quadratic hA hd hc g δ))
    (Submodule.sub_mem _ (defectEta_quadratic hA hd hc _ _)
      (over_quadratic _ (defectEta_quadratic hA hd hc g δ)))
  have e1 : G.over z + (z' - G.over z) = z' := Subtype.ext (add_sub_cancel _ _)
  have e2 : (theory G.odd A r).over w + (w' - (theory G.odd A r).over w) = w' :=
    Subtype.ext (add_sub_cancel _ _)
  rw [e1, e2] at h4
  have h5 := oddVariation_twice (g := g) (δ := δ) hG hA hd hc φ ψ z w hL
  have h6 := oddVariation_mod (P := P.extend) hG hA hd hc φ ψ (flowBulk hG hc g)
    (flowLine hA hd hc g δ) (z' - G.over z) (w' - (theory G.odd A r).over w) hL (m := m+1)
    (by omega) (p.comp (coeff P.parity)) (vanish_extend p hp) (hz ▸ mark_order h1)
    (hw ▸ mark_order h2)
  have h7 : wickAnomaly φ ψ B' Y' hG hA hd hc L =
      -oddVariation (P := P.extend) hG hA hd hc φ ψ (flowBulk hG hc g) (flowLine hA hd hc g δ)
        z' w' L := h3
  have h8 : parameterCoeff p ((coeff P.parity).lTensor _ (wickAnomaly φ ψ B' Y' hG hA hd hc L)) =
      -parameterCoeff (p.comp (coeff P.parity)) (oddVariation (P := P.extend) hG hA hd hc φ ψ
        (flowBulk hG hc g) (flowLine hA hd hc g δ) (z' - G.over z)
          (w' - (theory G.odd A r).over w) L) := by
    rw [h7, h4, map_neg, map_neg, map_add, map_add]
    rw [show (coeff P.parity).lTensor _ (oddVariation (P := P.extend) hG hA hd hc φ ψ
      (flowBulk hG hc g) (flowLine hA hd hc g δ) (G.over z) ((theory G.odd A r).over w) L) = 0
        from h5, map_zero, zero_add, parameterCoeff_coeff]
  rw [h8, h6, hz, hw, ← parameterCoeff_coeff, ← parameterCoeff_coeff, coeff_mark_tensor,
    coeff_mark_tensor, neg_add, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_smul, neg_smul,
    neg_neg, neg_neg]

/-- **D1 for a theory with a defect whose couplings have an unpaired letter in every term.** -/
theorem square_pinned (hB : Pinned B) (hY : PinnedLine Y) :
    squareBulk hG hc g = 0 ∧ squareLine hG hA hd hc g δ = 0 := by
  obtain ⟨⟨Z, hZ⟩, ⟨W, hW⟩⟩ := eta_pinned hG hA hd hc hB hY
  let B' : Presentation G P.extend (h+r+(t+s)) (flowBulk hG hc g) := Oriented.shift B Z
  let Y' : Presentation (theory G.odd A r) P.extend (h+t) (flowLine hA hd hc g δ) :=
    Oriented.shift Y W
  have ho (k : ℕ) : OrderAt P (k+1) (squareBulk hG hc g) ∧
      OrderAt P (k+1) (squareLine hG hA hd hc g δ) := by
    induction k with
    | zero =>
      exact ⟨coeff_order (bulkEta_quadratic hG (dim_pos hc) (flowBulk hG hc g)).1,
        coeff_order (defectEta_quadratic hA hd hc (flowBulk hG hc g) (flowLine hA hd hc g δ)).1⟩
    | succ k ih =>
      have he (p : Module.Dual ℂ R) (hp : ∀ x ∈ P.ideal^(k+1+1), p x = 0) :
          parameterCoeff p (squareBulk hG hc g) = 0 ∧
            parameterCoeff p (squareLine hG hA hd hc g δ) = 0 := by
        have hs (j : ℕ) : (-1 : ℂ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
        have ha {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
            (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
            G.integratedClass φ ((-1 : ℂ)^(h+r+(t+s)) • parameterCoeff p (squareBulk hG hc g)) +
              integral G.odd A φ ψ ((-1 : ℂ)^(h+t) •
                parameterCoeff p (squareLine hG hA hd hc g δ)) = 0 := by
          rw [map_smul, map_smul]
          by_contra hn
          obtain ⟨q, hq⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
          refine hq (tendsto_nhds_unique (f := fun _ : ℝ => _) (l := atTop) tendsto_const_nhds ?_)
          refine (shifted_large hG hA hd hc hB hY (hB.shift hZ) (hY.shift hW) φ ψ
            (q.comp (parameterCoeff p))).congr' ?_
          filter_upwards [eventually_gt_atTop 0] with L hL
          exact congrArg q
            (shifted_leading hG hA hd hc φ ψ B' Y' (Nat.succ_pos k) ih.1 ih.2 p hp hL)
        have hb := separate G A hc _ _ (fun φ ψ => ha φ ψ)
        have hb' : (-1 : ℂ)^(h+t) • parameterCoeff p (squareLine hG hA hd hc g δ) = 0 := by
          refine faithful G.odd A s _ fun φ ψ => ?_
          have := ha φ ψ
          rwa [hb, map_zero, zero_add] at this
        exact ⟨(smul_eq_zero.mp hb).resolve_left (hs _), (smul_eq_zero.mp hb').resolve_left (hs _)⟩
      exact ⟨(orderAt_iff _ _ _).mpr fun p hp => (he p hp).1,
        (orderAt_iff _ _ _).mpr fun p hp => (he p hp).2⟩
  exact ⟨orderAt_zero fun k => (ho k).1, orderAt_zero fun k => (ho k).2⟩

end Defect.Intrinsic
end HTProof.Pairing
end

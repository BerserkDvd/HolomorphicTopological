module

public import HTProof.Fields.DefectSquareShift
public import HTProof.Fields.DefectSquareLimit
public import HTProof.Fields.DefectCollisionClasses

/-!
# The derivative of the vector field along itself: the component on the defect

Layer F, for statement D1 of `SPEC.md` with a defect (section 7), for a defect without fields of its
own. Shift the couplings by an odd parameter `θ` times the vector field, whose component on the
defect has the sign `(-1)^(r+s)` of the codimension (`defectDirection`). The coefficient of `θ` in
the component `defectMC` of the vector field on the defect is zero at the shifted couplings
(`defect_square`). No equation for the couplings is assumed. The signs are those of
`DefectOriented.lean`.

The proof. The sum over the upper faces at the shifted couplings tends for `L → 0` to the integral
of the vector field on a test field. The coefficient of `θ` is, for `L > 0`, the sum over the upper
faces of the contracted graphs (`trace_shift`), which tends to zero (`traced_series`). So the
integral of the coefficient of `θ` in the vector field is zero for all test fields (`square_test`),
and this coefficient is zero because test fields detect interactions on the defect
(`square_presentation`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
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

open OddExtension
variable (hd : 0 < h+r+(t+s))
  {Z : Presentation G P (h+r+(t+s)+1) (G.eta hd hG P g)}
  {W : Presentation (labels G.odd h t r) P (h+t+1) (direction B Y hc)}
  (hz : ∀ i, Z.coeff i ∈ P.ideal^2) (hw : ∀ i, W.coeff i ∈ P.ideal^2)

include hz hw in
/-- For every test field the coefficient of `θ` is zero in the limit of the upper faces at the
shifted couplings. -/
theorem square_test :
    (coeff P.parity).lTensor _ (faces φ (shift B Z) (shift Y W) P.extend.bound).collision = 0 := by
  by_contra hn
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  let X := faces φ (shift B Z) (shift Y W) P.extend.bound
  let q : Module.Dual ℂ (Response σ (Ext P.parity)) :=
    (-1 : ℂ)^(h+r+(t+s)+1) • p.comp ((coeff P.parity).lTensor _)
  have hv := radial q X hc
  have he : (fun L => q (Marked.graphSeries (Upper.mk L) X)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun L => p (Series.eval (fun d => traced hc d L) (faces φ B Y P.bound)) := by
    refine eventually_nhdsWithin_of_forall fun L hL => ?_
    dsimp only
    rw [← trace_shift φ B Y hG hc hd hz hw hL,map_smul]
    rfl
  have hu := tendsto_nhds_unique (hv.congr' he) (traced_series hc p (faces φ B Y P.bound))
  exact (smul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hp) hu

include hz hw in
/-- The coefficient of `θ` in the component of the vector field on the defect is zero at the shifted
couplings, which are given by presentations. -/
theorem square_presentation :
    (coeff P.parity).lTensor _ (eta (shift B Z) (shift Y W) hc) = 0 := by
  refine (integral_eq_zero_iff G.odd t s _).mp ?_
  intro σ J _ _ _ ψ
  have he := square_test ψ B Y hG hc hd hz hw
  rw [collision_eta _ _ _ hc] at he
  have hm (x : Local G.odd h r ⊗[ℂ] Ext P.parity) :
      (integral G.odd h t r s ψ).rTensor R ((coeff P.parity).lTensor _ x) =
        (coeff P.parity).lTensor _ ((integral G.odd h t r s ψ).rTensor _ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  rw [hm]
  exact he

/-- **The component on the defect of the direction** in which the couplings are shifted: the vector
field `defectMC` with the sign `(-1)^(r+s)` of the codimension. -/
def defectDirection (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s)))
    (δ : Coupling G.odd P h t r) (hc : 0 < r+s) :=
  (-1 : ℂ)^(r+s) • defectMC P g δ hc

include B Y hG in
/-- The direction `defectDirection` can be computed from any presentations `B` and `Y` of the
couplings. -/
theorem direction_eq : defectDirection P g δ hc = direction B Y hc := by
  apply Subtype.ext
  change (-1 : ℂ)^(r+s) • (defectMC P g δ hc).val = (-1 : ℂ)^(r+s) • eta B Y hc
  rw [defectMC_eq B Y hG hc]
  rfl

/-- **The component of the vector field on the defect squares to zero**: its derivative along the
vector field, the coefficient of `θ` at the shifted couplings, is zero. -/
theorem defect_square (P : Parameters R) (g : G.SpaceAt P (h+r+(t+s)))
    (δ : Coupling G.odd P h t r) :
    (coeff P.parity).lTensor _
      (defectMC P.extend (G.shiftCoupling P g (G.eta hd hG P g))
        ((labels G.odd h t r).shiftCoupling P δ (defectDirection P g δ hc)) hc).val = 0 := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (labels G.odd h t r) P _ δ
  obtain ⟨Z,hZ⟩ := deep_presentation _ (G.eta_quadratic hd hG P g)
  obtain ⟨W,hW⟩ := deep_presentation _ (direction_quadratic B Y hc)
  rw [direction_eq B Y hG hc,defectMC_eq (shift B Z) (shift Y W) hG hc]
  exact square_presentation B Y hG hc hd hZ hW


end HTProof.Pairing.Defect.Oriented
end

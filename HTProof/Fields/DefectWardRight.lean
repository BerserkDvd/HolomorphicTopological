module

public import HTProof.Fields.DefectVariation
public import HTProof.Fields.DefectTarget

/-!
# The anomaly as the derivative of the action along the vector field

Layer F, for statement D3 of `SPEC.md` with a defect (section 7), for the sums of
`DefectOriented.lean`. The anomaly at the scale `L` is the derivative `variation` of the action in
the direction of the vector field (`ward_right`). The component in the bulk is `η(g)`. The component
on the defect is `eta` with the sign `(-1)^(r+s)` of the codimension (`direction`), because `θ`
passes integrals over planes of different dimensions. No equation for the couplings is assumed.
`ward_limit` is the same for the limit of the anomaly with a cutoff.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Oriented
open Operator Koszul JetWord Graph TensorProduct Function
open scoped Classical
variable {ι R σ J : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J]
  {h t r s n : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (φ : TestField G.odd (h+r) (t+s) σ J)
  (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (hG : G.fields.Compatible) (hc : 0 < r+s) {L : ℝ} (hL : 0 < L)

open Filter Topology

/-- **The component on the defect of the direction** in which the action is differentiated: `eta`
with the sign `(-1)^(r+s)` of the codimension. -/
def direction (codim : 0 < r+s) : (labels G.odd h t r).SpaceAt P (h+t+1) :=
  ⟨(-1 : ℂ)^(r+s) • eta B Y codim,
    Submodule.smul_mem _ _ (couplings_mono _ _ _ _ (Ideal.pow_le_self (by decide : 2 ≠ 0))
      (eta_quadratic B Y codim))⟩

/-- The component `direction` on the defect has coefficients in the square of the ideal of the
parameters. -/
theorem direction_quadratic :
    (direction B Y hc).val ∈ couplings P.parity (labels G.odd h t r).odd h (P.ideal^2) (h+t+1) :=
  Submodule.smul_mem _ _ (eta_quadratic B Y hc)

include hL in
/-- **The anomaly at the scale `L` is the derivative of the action along the vector field**, for all
couplings. -/
theorem ward_right (hd : 0 < h+r+(t+s)) :
    anomaly φ B Y hG hc L =
      variation φ P g δ hG hc (G.eta hd hG P g) (direction B Y hc) L := by
  rw [ward_classes φ B Y hG hc hL hd,
    variation_eq φ B Y hG hc hL hd (G.eta_quadratic hd hG P g) (direction_quadratic B Y hc)]
  have he : (-1 : ℂ)^(r+s) • (direction B Y hc).val = eta B Y hc := by
    change (-1 : ℂ)^(r+s) • ((-1 : ℂ)^(r+s) • eta B Y hc) = _
    rw [smul_smul,negOne_sq,one_smul]
  erw [he]

variable {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)

include B Y hL in
/-- The anomaly with the cutoff `ε` tends to the derivative of the action along the vector field for
`ε → 0`. -/
theorem ward_limit (hd : 0 < h+r+(t+s)) {b : ℕ} (hb : P.ideal^b = ⊥) :
    Tendsto (fun ε => p (regulatedAnomaly φ B Y b ε L)) (𝓝[>] 0)
      (𝓝 (p (variation φ P g δ hG hc (G.eta hd hG P g) (direction B Y hc) L))) := by
  rw [← ward_right φ B Y hG hc hL hd]
  exact anomaly_limit φ B Y hG hc p hL hb

end HTProof.Pairing.Defect.Oriented
end

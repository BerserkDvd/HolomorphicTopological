module

public import HTProof.Fields.FiniteCouplingIndependence

/-!
# The action and the vector field for couplings which need not be small

Layer F, for statement D12 of `SPEC.md`, section 7. The effective action (`FiniteCoupling.action`),
its anomaly (`FiniteCoupling.anomaly`) and the vector field on the coupling of the defect
(`FiniteCoupling.eta`) are defined here as functions of the couplings. They are the sums over graphs
for chosen presentations of the couplings, and any other presentations give the same (`action_eq`,
`anomaly_eq`, `eta_eq`). The vector field has small coefficients. All three commute with morphisms
of parameter algebras. For small couplings on the defect they are those of statement D8
(`action_ofSmall`, `anomaly_ofSmall`, `eta_ofSmall`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.FiniteCoupling

open Operator TensorProduct Koszul Operator.PairingData
open Quantum (Change)
open scoped Classical

variable {ι κ σ J R V : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

section Definitions

variable (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)

/-- **The effective action** for a coupling on the defect which need not be small: the sum over the
connected graphs for chosen presentations of the couplings. -/
def action (L : ℝ) : Response σ R :=
  Finite.valueAt (fun ℏ b y N => Finite.action φ ψ ℏ b y N L) g δ

/-- **The anomaly of the effective action**, that is, the left side of the master equation. -/
def anomaly (L : ℝ) : Response σ R :=
  Finite.valueAt (fun ℏ b y N => Finite.anomaly φ ψ ℏ b y N L) g δ

/-- **The vector field on the coupling of the defect.** Its value has small coefficients. -/
def eta : (theory G.odd A r).SpaceAt P (h+t+1) :=
  ⟨Finite.valueAt (fun ℏ b y N => Finite.eta (G := G) (A := A) ℏ b y hd hc N) g δ,
    Finite.eta_mem (Family.small_presentation _) δ.prop.choose_spec.small hd hc
      (Family.homogeneous_presentation _) δ.prop.choose_spec.homogeneous _⟩

end Definitions

section Presentations

variable {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}
  (B : Presentation G P (h+r+(t+s)) g) {y : Family (Label ι κ r) h R}
  (hy : Presents G A P y δ.val) {N : ℕ} (hN : Finite.vertexBound P (.ofPresentation B) ≤ N)

include hy hN

include hG hA hd hc in
/-- The action can be computed from any presentation of the couplings. -/
theorem action_eq {L : ℝ} (hL : 0 < L) :
    action φ ψ g δ L = Finite.action φ ψ P.hbar (.ofPresentation B) y N L :=
  (Finite.action_graphSum hG hA hd hc φ ψ hL).value_eq B hy hN

include hG hA hd hc in
/-- The anomaly can be computed from any presentation of the couplings. -/
theorem anomaly_eq {L : ℝ} (hL : 0 < L) :
    anomaly φ ψ g δ L = Finite.anomaly φ ψ P.hbar (.ofPresentation B) y N L :=
  (Finite.anomaly_graphSum hG hA hd hc φ ψ hL).value_eq B hy hN

include hA in
/-- The vector field can be computed from any presentation of the couplings. -/
theorem eta_eq : (eta hd hc g δ).val =
    Finite.eta (G := G) (A := A) P.hbar (.ofPresentation B) y hd hc N :=
  (Finite.eta_graphSum hA hd hc).value_eq B hy hN

end Presentations

section Natural

variable (f : Change P Q) (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)

include hG hA hd hc in
/-- **The effective action commutes with morphisms of parameter algebras.** -/
theorem action_natural {L : ℝ} (hL : 0 < L) :
    f.alg.toLinearMap.lTensor _ (action φ ψ g δ L) =
      action (P := Q) φ ψ (Quantum.transport G f g) (δ.transport f) L :=
  (Finite.action_graphSum hG hA hd hc φ ψ hL).value_natural f g δ

include hG hA hd hc in
/-- The anomaly commutes with morphisms of parameter algebras. -/
theorem anomaly_natural {L : ℝ} (hL : 0 < L) :
    f.alg.toLinearMap.lTensor _ (anomaly φ ψ g δ L) =
      anomaly (P := Q) φ ψ (Quantum.transport G f g) (δ.transport f) L :=
  (Finite.anomaly_graphSum hG hA hd hc φ ψ hL).value_natural f g δ

include hA in
/-- **The vector field commutes with morphisms of parameter algebras.** -/
theorem eta_natural : f.alg.toLinearMap.lTensor _ (eta hd hc g δ).val =
    (eta (P := Q) hd hc (Quantum.transport G f g) (δ.transport f)).val :=
  (Finite.eta_graphSum hA hd hc).value_natural f g δ

end Natural

section Small

variable (g : G.SpaceAt P (h+r+(t+s))) (δ : Coupling G.odd A P r)

/-- **For small couplings** this is the action of statement D8. -/
theorem action_ofSmall {L : ℝ} (hL : 0 < L) :
    action φ ψ g (.ofSmall δ) L = coupledAction hG hA hd hc φ ψ g δ L := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  rw [action_eq hG hA hd hc φ ψ (δ := .ofSmall δ) B (.ofPresentation Y)
      (le_max_left _ P.bound) hL,
    Finite.action_presentation φ ψ B Y hG hA hd hc (le_max_right _ _) hL,
    coupledAction_eq hG hA hd hc B Y φ ψ hL]

/-- For small couplings this is the anomaly of statement D8. -/
theorem anomaly_ofSmall (B : Presentation G P (h+r+(t+s)) g)
    (Y : Presentation (theory G.odd A r) P (h+t) δ) {L : ℝ} (hL : 0 < L) :
    anomaly φ ψ g (.ofSmall δ) L = wickAnomaly φ ψ B Y hG hA hd hc L := by
  rw [anomaly_eq hG hA hd hc φ ψ (δ := .ofSmall δ) B (.ofPresentation Y)
      (le_max_left _ P.bound) hL,
    Finite.anomaly_presentation φ ψ B Y hG hA hd hc (le_max_right _ _) hL]

/-- **For small couplings** this is the vector field of statement D8. -/
theorem eta_ofSmall : eta hd hc g (.ofSmall δ) = defectEta hA hd hc g δ := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) P _ δ
  refine Subtype.ext ?_
  rw [eta_eq hA hd hc (δ := .ofSmall δ) B (.ofPresentation Y) (le_max_left _ P.bound),
    Finite.eta_presentation B Y hA hd hc (le_max_right _ _), defectEta_eq hA hd hc B Y]

end Small

end HTProof.Pairing.Defect.Intrinsic.FiniteCoupling
end

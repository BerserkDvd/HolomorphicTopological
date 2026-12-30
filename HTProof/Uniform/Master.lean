module

public import HTProof.Uniform.Action

/-!
# The master equation for each number of traces

Layer D, for statement M3 of `SPEC.md`, section 8. Statements D2 to D4 hold for the part of the effective action of a
uniform coupling with `b` traces, for every `b`.

* D2: the regulated sums converge without counterterms (`tendsto_action`), and at small scales the effective action
  tends to the integral of the terms of `g` with `b` words (`action_small` in `SmallScale.lean`).
* D3: the left side of the master equation is the derivative of the effective action along `η_∞`. In Lean it is minus
  the coefficient of `θ` on the right (`anomaly_variation`). As in D3 of the library this is the coefficient on the
  left, because the action is even. That is not a theorem here.
* D4: `η_∞(g) = 0` if and only if the left side of the master equation is zero on all test fields, for all finite sets
  of indices and all `b`, at one positive scale (`eta_eq_zero_iff`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Pairing.Operator.PairingData (loopSign)
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T : ℕ} {R S : Type} [Ring R]
  [Algebra ℂ R] [Ring S] [Algebra ℂ S] {G : PairingData ι H T} {P : Parameters R}

/-! ## Limits -/

section Limits

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (g : Space q G P (H + T)) {τ : I → A}
  [Fintype I] (φ : TestField (G.matrices q τ).odd H T σ J) {f : TraceFamily q H (Coeff A R)}
  (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val) {N : ℕ} (hN : P.ideal ^ N = ⊥) {L : ℝ}
  (hL : 0 < L) (b : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] (p : Response σ (Coeff A R) →ₗ[ℂ] V)
include hd hG hq hf hg hN hL

/-- **D2 for `b` traces.** The regulated sums converge without counterterms. Their limit is the effective action. -/
theorem tendsto_action : Tendsto (fun ε => p (IntegralSum.value (regulated ε L)
    (f.expansion (Names.self G) φ (wickOrder (H + T)) N b))) (𝓝[>] 0) (𝓝 (p (g.action φ L b))) := by
  rw [action_eq hd hG hq g φ hL hf hg hN]
  exact IntegralSum.cutoff _ p hd hL

/-- The regulated left sides of the master equation converge. -/
theorem tendsto_anomaly : Tendsto (fun ε => p (IntegralSum.value (TestIntegral.defect ε L)
    (f.expansion (Names.self G) φ (masterOrder (H + T)) N b))) (𝓝[>] 0) (𝓝 (p (g.anomaly φ L b))) := by
  rw [anomaly_eq hd hG hq g φ hL hf hg hN]
  exact IntegralSum.ward _ p hd hL

end Limits

/-! ## Maps of the parameters -/

section Theta

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A linear map of the parameters, for functions of the number of traces. -/
def mapWordsBy (u : R →ₗ[ℂ] S) : (ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] (ℕ →₀ V ⊗[ℂ] Coeff A S) :=
  Finsupp.mapRange.linearMap ((Coeff.mapBy u).lTensor V)

theorem mapWordsBy_single (u : R →ₗ[ℂ] S) (b : ℕ) (x : V ⊗[ℂ] Coeff A R) :
    mapWordsBy u (Finsupp.single b x) = Finsupp.single b ((Coeff.mapBy u).lTensor V x) :=
  Finsupp.mapRange_single (hf := map_zero ((Coeff.mapBy u).lTensor V))

theorem mapWordsBy_scale (u : R →ₗ[ℂ] S) (n : ℕ) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) :
    mapWordsBy u (scaleWords n y) = scaleWords n (mapWordsBy u y) := by
  refine LinearMap.congr_fun (f := (mapWordsBy u).comp (scaleWords n)) (g := (scaleWords n).comp (mapWordsBy u))
    (Finsupp.lhom_ext fun b x => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scaleWords_single, map_smul, mapWordsBy_single, scaleWords_single]

theorem boundaryTotal_mapWordsBy {P : Parameters R} {P' : Parameters S} {u : R →ₗ[ℂ] S}
    (hu : ∀ r, u (P.hbar * r) = P'.hbar * u r) (N : A → ℕ) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) :
    boundaryTotal P' N (mapWordsBy u y) = u.lTensor V (boundaryTotal P N y) := by
  refine LinearMap.congr_fun (f := (boundaryTotal P' N).comp (mapWordsBy u))
    (g := (u.lTensor V).comp (boundaryTotal P N))
    (Finsupp.lhom_ext fun b x => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapWordsBy_single, boundaryTotal, boundaryTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  refine LinearMap.congr_fun (congrArg _ (LinearMap.ext fun c => ?_)) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, boundaryValue_apply, boundaryValue_apply, Coeff.value_mapBy hu,
    map_hbar_pow hu]

variable (P) in
/-- The coefficient of `θ`, for functions of the number of traces. -/
abbrev thetaPart : (ℕ →₀ V ⊗[ℂ] Coeff A (OddExtension.Ext P.parity)) →ₗ[ℂ] (ℕ →₀ V ⊗[ℂ] Coeff A R) :=
  mapWordsBy (coeff P.parity)

end Theta

/-! ## The master equation -/

section Master

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G) (g : Space q G P (H + T)) {τ : I → A}
  [Fintype I] (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ} (hL : 0 < L)
include hd hG hq hL

theorem action_blockField {K : Type} [Fintype K] (κ : K → A) (n : ℕ) :
    g.action (blockField κ n φ) L = scaleWords n (g.action φ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [action_eq hd hG hq g φ hL hf hg P.nil, action_eq hd hG hq g _ hL hf hg P.nil,
    expansion_blockField κ n φ (TestIntegral.effective_linear hd hL)]

theorem anomaly_blockField {K : Type} [Fintype K] (κ : K → A) (n : ℕ) :
    g.anomaly (blockField κ n φ) L = scaleWords n (g.anomaly φ L) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  rw [anomaly_eq hd hG hq g φ hL hf hg P.nil, anomaly_eq hd hG hq g _ hL hf hg P.nil,
    expansion_blockField κ n φ (TestIntegral.insertion_linear hd hL)]

/-- The value of the effective action at `g + θ η_∞(g)`. -/
theorem action_shift_value (ħ : R) (he : P.parity ħ = ħ) : (coeff P.parity).lTensor _
    ((G.matrices q τ).wickAction φ (P.atLoop ħ he).extend ((G.matrices q τ).shiftCoupling (P.atLoop ħ he) (g.ev τ ħ he)
      ((G.matrices q τ).eta hd (matrices_compatible q τ hG) ((P.atLoop ħ he).withLoop (loopSign (H + T)))
        (g.ev τ ħ he)))
        (matrices_compatible q τ hG) hd L) =
      boundaryTotal (P.atLoop ħ he) (sizes τ) (thetaPart P (Space.action (g.shift (eta hd hG hq g)) φ L)) := by
  let Q := P.atLoop ħ he
  refine Eq.trans ?_ (boundaryTotal_mapWordsBy (P := Q.extend) (P' := Q) (coeff_hbar Q) (sizes τ)
    (Space.action (g.shift (eta hd hG hq g)) φ L)).symm
  refine congrArg _ (Eq.trans ?_ (action_ev (P := P.extend) hd hG hq (g.shift (eta hd hG hq g)) φ hL
    (base P.parity ħ) Q.extend.even))
  refine congrArg (fun y => (G.matrices q τ).wickAction φ Q.extend y (matrices_compatible q τ hG) hd L) (Subtype.ext ?_)
  refine Eq.trans ?_ (value_shift (P := Q) g (eta hd hG hq g) (G.matrices q τ) (Names.self G)).symm
  exact congrArg (fun y => ((G.matrices q τ).shiftCoupling Q (g.ev τ ħ he) y).val) (eta_ev hd hG hq g τ ħ he).symm

/-- **D3 for each number of traces.** The left side of the master equation is minus the coefficient of `θ` on the
right in the effective action at `g + θ η_∞(g)`. -/
theorem anomaly_variation :
    g.anomaly φ L = -thetaPart P (Space.action (g.shift (eta hd hG hq g)) φ L) := by
  refine eq_neg_iff_add_eq_zero.mpr (eq_zero_of_blockTypes P τ _ fun n K _ κ ħ _ => ?_)
  rw [map_add, ← mapWordsBy_scale, ← anomaly_blockField hd hG hq g φ hL κ n,
    ← action_blockField hd hG hq (g.shift (eta hd hG hq g)) φ hL κ n, map_add]
  let χ := blockField κ n φ
  have h1 := anomaly_ev hd hG hq g χ hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  have h2 := action_shift_value hd hG hq g χ hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)
  refine (congrArg₂ (· + ·) h1.symm h2.symm).trans ?_
  rw [PairingData.wickDefect_variation _ χ (P.atLoop (algebraMap ℂ R ħ) (P.parity.commutes ħ)) _ _ hd hL]
  exact neg_add_cancel _

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4 for each number of traces.** `η_∞(g) = 0` if and only if the left side of the master equation is zero, for
all finite sets of indices, all test fields and all numbers of traces, at one scale `L > 0`. -/
theorem eta_eq_zero_iff : eta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd H T σ J), g.anomaly φ L = 0 := by
  constructor
  · intro h I _ τ σ J _ _ _ φ
    refine eq_zero_of_blockTypes P τ _ fun n K _ κ ħ h0 => ?_
    rw [← anomaly_blockField hd hG hq g φ hL κ n]
    refine (anomaly_ev hd hG hq g (blockField κ n φ) hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)).symm.trans ?_
    exact (PairingData.wick_consistency _ (P.atNumber ħ) _ (matrices_compatible q _ hG) hd L hL).mp
      ((solution_iff_complex hd hG hq g).mp h _ _ ħ h0).zero _
  · intro h
    refine (solution_iff_complex hd hG hq g).mpr fun I _ τ ħ h0 => Bulk.solve _ hd _ _ _ ?_
    refine (PairingData.wick_consistency _ (P.atNumber ħ) _ (matrices_compatible q _ hG) hd L hL).mpr ?_
    intro σ J _ _ _ φ
    refine (anomaly_ev hd hG hq g φ hL (algebraMap ℂ R ħ) (P.parity.commutes ħ)).trans ?_
    rw [h I τ φ, map_zero]

end Master

end HTProof.Uniform
end

module

public import HTProof.Uniform.GenusParts
public import HTProof.Uniform.SmallScale

/-!
# The effective action by genus and number of traces

Layer D, statement M3 of `SPEC.md`, section 8. For a uniform coupling `g`, a test field `φ` with values in matrices and
even parameters `λ_a` the part of the effective action of the genus `k` with `b` traces is `g.actionAt φ L λ k b`. It is
the value at `ν_a = λ_a` of a polynomial in the `ν_a`. The left side of the master equation is `g.anomalyAt φ L λ k b`.

* `action_ev_genus`, `anomaly_ev_genus`: for all finite sets of indices, `N_a` of the type `a`, and all even `ħ` the
  effective action of the theory of the matrix entries is the sum over `k` and `b` of `ħ^(2k+b-1)` times these parts at
  `λ_a = ħ N_a`. The parts with `b = 0` are zero (`actionAt_zero`, `anomalyAt_zero`). By `regulated_ev_genus` the same
  holds with a cutoff, for the sums which belong to a presentation of `g` by words.
* `tendsto_actionAt`, `actionAt_small`: statement D2 for each `k` and `b`.
* `tendsto_anomalyAt`, `anomalyAt_variation`: statement D3 for each `k` and `b`.
* `eta_eq_zero_iff_anomalyAt`: statement D4. `η_∞(g) = 0` if and only if all parts of the left side of the master
  equation are zero, at one scale `L > 0`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open OddExtension (base coeff gen)
open scoped Classical

variable {ι A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T : ℕ} {R S V : Type} [Ring R]
  [Algebra ℂ R] [Ring S] [Algebra ℂ S] [AddCommGroup V] [Module ℂ V] {G : PairingData ι H T} {P : Parameters R}

/-! ## The parts of a function of the number of traces -/

/-- The part of the genus `k` with `b` traces, at `ν_a = λ_a` for even parameters `λ_a`. -/
def partAt (P : Parameters R) (l : A → {r : R // P.parity r = r}) (k b : ℕ) :
    (ℕ →₀ V ⊗[ℂ] Coeff A R) →ₗ[ℂ] V ⊗[ℂ] R :=
  ((Boundary.at P l).toLinearMap.lTensor V).comp ((Finsupp.lapply (k, b)).comp (surfaceParts (V := V)).toLinearMap)

theorem partAt_apply (l : A → {r : R // P.parity r = r}) (k b : ℕ) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) :
    partAt P l k b y = (Boundary.at P l).toLinearMap.lTensor V (genusExpansion (y b) k) := rfl

/-- **The sum over the genus and the number of traces**, a finite sum. -/
theorem boundaryTotal_eq_finsum (P : Parameters R) (N : A → ℕ) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) :
    boundaryTotal P N y = ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (P.hbar ^ (2 * x.1 + (x.2 - 1)))).lTensor V
      (partAt P (boundarySizes P N) x.1 x.2 y) := by
  rw [boundaryTotal_eq, Finsupp.sum, finsum_eq_sum_of_support_subset (s := (surfaceParts y).support)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [surfaceValue, LinearMap.lTensor_comp]
    rfl
  · intro x hx
    rw [Function.mem_support] at hx
    refine Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h => hx ?_)
    change (LinearMap.lTensor V _) ((Boundary.at P _).toLinearMap.lTensor V (surfaceParts y x)) = 0
    rw [h, map_zero, map_zero]

/-- Only finitely many parts are not zero. -/
theorem finite_partAt (y : ℕ →₀ V ⊗[ℂ] Coeff A R) :
    {x : ℕ × ℕ | ∃ (P : Parameters R) (l : A → {r : R // P.parity r = r}), partAt P l x.1 x.2 y ≠ 0}.Finite :=
  (surfaceParts y).support.finite_toSet.subset fun x ⟨P, l, hx⟩ => Finset.mem_coe.mpr
    (Finsupp.mem_support_iff.mpr fun h => hx (by
      change (Boundary.at P _).toLinearMap.lTensor V (surfaceParts y x) = 0
      rw [h, map_zero]))

/-- A function of the number of traces is zero if all its parts are zero for complex `λ_a`. -/
theorem eq_zero_of_partAt (P : Parameters R) (y : ℕ →₀ V ⊗[ℂ] Coeff A R) (h : ∀ (l : A → ℂ) (k b : ℕ),
    partAt P (fun a => ⟨algebraMap ℂ R (l a), P.parity.commutes _⟩) k b y = 0) : y = 0 := by
  refine surfaceParts.map_eq_zero_iff.mp (Finsupp.ext fun x => ?_)
  exact Boundary.eq_zero_of_at P _ fun l => h l x.1 x.2

/-- Even parameters as parameters of the algebra with one more odd parameter `θ`. -/
def includeEven (P : Parameters R) (l : A → {r : R // P.parity r = r}) (a : A) :
    {x : OddExtension.Ext P.parity // P.extend.parity x = x} :=
  ⟨base P.parity (l a).1, (OddExtension.parity_base P.parity _).trans (congrArg _ (l a).2)⟩

theorem aeval_includeEven (l : A → {r : R // P.parity r = r}) (f : MvPolynomial A ℂ) :
    ((MvPolynomial.aeval (boundaryPoint P.extend (includeEven P l)) f : Subalgebra.center ℂ _) :
      OddExtension.Ext P.parity) =
        base P.parity (MvPolynomial.aeval (boundaryPoint P l) f : Subalgebra.center ℂ R) := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact ((base P.parity).commutes z).symm
  | add f g hf hg => rw [map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, hf, hg, map_add]
  | mul_X f a hf =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, hf, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

/-- The coefficient of `θ` commutes with the parts. The `λ_a` do not contain `θ`. -/
theorem partAt_theta (l : A → {r : R // P.parity r = r}) (k b : ℕ)
    (y : ℕ →₀ V ⊗[ℂ] Coeff A (OddExtension.Ext P.parity)) : partAt P l k b (thetaPart P y) =
      (coeff P.parity).lTensor V (partAt P.extend (includeEven P l) k b y) := by
  rw [partAt_apply, partAt_apply]
  change (Boundary.at P l).toLinearMap.lTensor V (genusExpansion ((Coeff.mapBy (coeff P.parity)).lTensor V (y b)) k) = _
  rw [genusExpansion_mapBy, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  refine LinearMap.congr_fun (congrArg _ (TensorProduct.ext' fun f r => ?_)) _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
  change Boundary.at P l (f ⊗ₜ[ℂ] coeff P.parity r) = _
  rw [Boundary.at_tmul, Boundary.at_tmul, aeval_includeEven, OddExtension.coeff_mul, OddExtension.coeff_base,
    OddExtension.body_base, zero_mul, add_zero]

/-! ## The effective action -/

namespace Space

variable {τ : I → A} [Fintype I] (g : Space q G P (H + T)) (φ : TestField (G.matrices q τ).odd H T σ J) (L : ℝ)
  (l : A → {r : R // P.parity r = r}) (k b : ℕ)

/-- **The part `W^L_{k,b}(g;λ)(φ)` of the effective action** of the genus `k` with `b` traces. -/
def actionAt : Response σ R := partAt P l k b (g.action φ L)

/-- **The part of the left side of the master equation** of the genus `k` with `b` traces. -/
def anomalyAt : Response σ R := partAt P l k b (g.anomaly φ L)

/-- There is no part without traces, because in every graph a field remains. -/
theorem actionAt_zero : g.actionAt φ L l k 0 = 0 := by
  rw [actionAt, partAt_apply, action, evaluateSum_zero _ (TraceFamily.expansion_zero _ _ _ _ _), map_zero,
    Finsupp.zero_apply, map_zero]

/-- There is no part without traces, because in every graph a field remains. -/
theorem anomalyAt_zero : g.anomalyAt φ L l k 0 = 0 := by
  rw [anomalyAt, partAt_apply, anomaly, evaluateSum_zero _ (TraceFamily.expansion_zero _ _ _ _ _), map_zero,
    Finsupp.zero_apply, map_zero]

end Space

variable (hd : 0 < H + T) (hG : G.fields.Compatible) (hq : Opposite q G)

include hq in
/-- **M3 with a cutoff.** For every family of products of words, every function `v` of the graphs, for example the
regulated integral, and every even `ħ` the sum over the graphs in the theory of the matrix entries is the sum over the
genus `k` and the number `b` of traces of `ħ^(2k+b-1)` times the parts at `λ_a = ħ N_a` of the sum for the words
without indices. -/
theorem regulated_ev_genus (f : TraceFamily q H (Coeff A R)) (P : Parameters R) {τ : I → A} [Fintype I]
    (φ : TestField (G.matrices q τ).odd H T σ J) (v : TestIntegral H T → ℂ) (s : ℕ → ℂ) (N : ℕ) :
    IntegralSum.value v ((G.matrices q τ).weightedExpansion φ P.hbar (f.expand (Names.self G) P).word
      (f.expand (Names.self G) P).parity (f.expand (Names.self G) P).coeff s N) =
        ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (P.hbar ^ (2 * x.1 + (x.2 - 1)))).lTensor _ (partAt P
          (boundarySizes P (sizes τ)) x.1 x.2 (evaluateSum (IntegralSum.value v)
            (f.expansion (Names.self G) φ s N))) := by
  rw [regulated_ev hq, boundaryTotal_eq_finsum]

variable (g : Space q G P (H + T)) {τ : I → A} [Fintype I] (φ : TestField (G.matrices q τ).odd H T σ J) {L : ℝ}
  (hL : 0 < L)

section Values
include hq hL

/-- **M3: the values.** For every even `ħ` the effective action of the theory of the matrix entries is the sum over the
genus `k` and the number `b` of traces of `ħ^(2k+b-1) W^L_{k,b}(g; ħ N)(φ)`. Only finitely many terms are not zero. -/
theorem action_ev_genus (ħ : R) (he : P.parity ħ = ħ) :
    (G.matrices q τ).wickAction φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (ħ ^ (2 * x.1 + (x.2 - 1)))).lTensor _
        (g.actionAt φ L (boundarySizes (P.atLoop ħ he) (sizes τ)) x.1 x.2) := by
  rw [action_ev hd hG hq g φ hL ħ he, boundaryTotal_eq_finsum]
  rfl

/-- The values of the left side of the master equation. -/
theorem anomaly_ev_genus (ħ : R) (he : P.parity ħ = ħ) :
    (G.matrices q τ).wickDefect φ (P.atLoop ħ he) (g.ev τ ħ he) (matrices_compatible q τ hG) hd L =
      ∑ᶠ x : ℕ × ℕ, (LinearMap.mulLeft ℂ (ħ ^ (2 * x.1 + (x.2 - 1)))).lTensor _
        (g.anomalyAt φ L (boundarySizes (P.atLoop ħ he) (sizes τ)) x.1 x.2) := by
  rw [anomaly_ev hd hG hq g φ hL ħ he, boundaryTotal_eq_finsum]
  rfl

end Values

/-! ## Statements D2 to D4 for each genus and each number of traces -/

variable (l : A → {r : R // P.parity r = r}) (k b : ℕ)

section Limits

variable {f : TraceFamily q H (Coeff A R)} (hf : f.Good G.odd P (fun _ => False) (H + T)) (hg : f.sum G.odd = g.val)
  {N : ℕ} (hN : P.ideal ^ N = ⊥) {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W] (p : Response σ R →ₗ[ℂ] W)
include hd hG hq

section
include hL hf hg hN

/-- **D2.** The part of the genus `k` with `b` traces of the regulated sums converges without counterterms. -/
theorem tendsto_actionAt : Tendsto (fun ε => p (partAt P l k b (evaluateSum (IntegralSum.value (regulated ε L))
    (f.expansion (Names.self G) φ (wickOrder (H + T)) N)))) (𝓝[>] 0) (𝓝 (p (g.actionAt φ L l k b))) :=
  tendsto_action hd hG hq g φ hf hg hN hL b (p.comp (((Boundary.at P l).toLinearMap.lTensor _).comp
    ((Finsupp.lapply k).comp (genusExpansion (V := Grassmann σ)).toLinearMap)))

/-- The parts of the regulated left sides of the master equation converge. -/
theorem tendsto_anomalyAt : Tendsto (fun ε => p (partAt P l k b
    (evaluateSum (IntegralSum.value (TestIntegral.defect ε L))
    (f.expansion (Names.self G) φ (masterOrder (H + T)) N)))) (𝓝[>] 0) (𝓝 (p (g.anomalyAt φ L l k b))) :=
  tendsto_anomaly hd hG hq g φ hf hg hN hL b (p.comp (((Boundary.at P l).toLinearMap.lTensor _).comp
    ((Finsupp.lapply k).comp (genusExpansion (V := Grassmann σ)).toLinearMap)))

end

/-- **D2 at small scales.** For `L → 0` the part of the genus `k` with `b` traces tends to the integral of the terms
of `g` with `ħ^(2k)` and `b` words, at `ν_a = λ_a`. -/
theorem actionAt_small : Tendsto (fun L => p (g.actionAt φ L l k b)) (𝓝[>] 0)
    (𝓝 (p (partAt P l k b (wordIntegral (G.matrices q τ) (Names.self G) φ g.val)))) :=
  action_small hd hG hq g φ b (p.comp (((Boundary.at P l).toLinearMap.lTensor _).comp
    ((Finsupp.lapply k).comp (genusExpansion (V := Grassmann σ)).toLinearMap)))

end Limits

include hL

/-- **D3.** The part of the left side of the master equation of the genus `k` with `b` traces is minus the coefficient
of `θ` on the right in the same part of the effective action at `g + θ η_∞(g)`. -/
theorem anomalyAt_variation : g.anomalyAt φ L l k b = -(coeff P.parity).lTensor _
    (Space.actionAt (g.shift (eta hd hG hq g)) φ L (includeEven P l) k b) := by
  refine (congrArg (partAt P l k b) (anomaly_variation hd hG hq g φ hL)).trans ?_
  exact (map_neg (partAt P l k b) _).trans (congrArg Neg.neg (partAt_theta l k b _))

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
/-- **D4.** `η_∞(g) = 0` if and only if the parts of the left side of the master equation are zero for all `k` and
`b`, all finite sets of indices, all test fields and all even `λ_a`, at one scale `L > 0`. -/
theorem eta_eq_zero_iff_anomalyAt : eta hd hG hq g = 0 ↔
    ∀ (I : Type) [Fintype I] (τ : I → A) ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField (G.matrices q τ).odd H T σ J) (l : A → {r : R // P.parity r = r}) (k b : ℕ),
        g.anomalyAt φ L l k b = 0 := by
  refine (eta_eq_zero_iff hd hG hq g hL).trans (forall_congr' fun I => ⟨fun h _ τ σ J _ _ _ φ l k b => ?_, fun h => ?_⟩)
  · rw [Space.anomalyAt, h τ φ, map_zero]
  · intro _ τ σ J _ _ _ φ
    exact eq_zero_of_partAt P _ fun l k b => h τ φ _ k b

end HTProof.Uniform
end

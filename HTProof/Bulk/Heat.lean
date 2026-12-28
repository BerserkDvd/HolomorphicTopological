module

public import HTProof.Fields.DualConsistency
public import HTProof.Fields.HeatExistence
public import HTProof.Fields.QuantumFirstOrder

/-!
# The main theorems for bulk theories

Statements D1–D5 of `SPEC.md`, for the sums over graphs with the signs of section 4.3.

* `offShell`: for every coupling `g` the regulated sums have a limit at every scale `L > 0`, and the
  left side of the master equation is the derivative of the effective action along eta.
* `solve`, `Solution.heat`, `Solution.master`: if `η(g) = 0`, the master equation holds at every
  scale.
* `solution_iff`: if the master equation holds at one scale `L > 0`, then `η(g) = 0`.
* `firstOrder`, `bothParities`: at a zero of eta a perturbation of first order solves the master
  equation if and only if the differential of D5 is zero on it.

In Lean eta is written without the sign `χ` and is taken at the loop parameter `loopSign (H+T) • ħ`
(`signed`). The action and the master equation use the loop parameter `ħ`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Bulk

open HTProof.Pairing Operator Quantum OddExtension Filter Topology
open scoped TensorProduct

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (P : Parameters R) (g : G.SpaceAt P (H + T))

/-- The parameters at which eta is taken: `ħ` is replaced by `loopSign (H+T) • ħ`. This is
`(-1)^((H+T)/2) ħ` for `H+T` even and `ħ` for `H+T` odd. For `T ≥ 1` it does not change the equation
`η(g) = 0` (`eta_loopSign`). -/
abbrev signed (H T : ℕ) (P : Parameters R) :=
  P.withLoop (PairingData.loopSign (H + T))

/-- The master equation on all test fields, at a *single* scale. `wickDefect` is its left side. -/
def Master (L : ℝ) : Prop :=
  ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
    G.wickDefect φ P g hG hd L = 0

/-- D1 through D3 before imposing the master equation. -/
structure OffShell : Prop where
  square : G.variation hd hG (signed H T P) g (G.eta hd hG (signed H T P) g) = 0
  functions : ∀ F, differential G hd hG (differential G hd hG F) = 0
  /-- D2(a). Every integral in the regulated action converges absolutely, jointly in the positions
  and the times. A divergent integral would be zero in Lean, so this is not implied by `limits`. It
  does not cover the integrals in the regulated master equation: those over the faces `t_e = L` and
  those with the differentiated test form. For these the integrals over the positions, after the
  integration over the times, converge absolutely (`Wick.integrable_propagatorsHeat` and
  `Wick.integrable_propagators` in `Universal/WickMaster.lean`). -/
  absolute : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd H T σ J) (X : G.Presentation P (H+T) g) (s : ℕ → ℂ) (b : ℕ) {ε : ℝ},
    0 < ε → ∀ (L : ℝ), ∀ d ∈ (G.weightedExpansion φ P.hbar X.word X.parity X.coeff s b).support,
      TestIntegral.absolute ε L d
  smallScale : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd H T σ J) {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N),
    Tendsto (fun L => p (G.wickAction φ P g hG hd L)) (𝓝[>] 0)
      (𝓝 (p ((G.integratedClass φ).rTensor R g.val)))
  /-- The limits of the regulated sums as `ε → 0`. The regulated sums are sums over the connected
  pairings of Feynman integrals, with the propagators in front of the remaining fields as in Wick's
  theorem. See `Wick.regulated_sum` and `Wick.defect_sum` in `Fields/FeynmanSums.lean`, which
  `HTProof.Bulk` does not import. -/
  limits : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd H T σ J) {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N)
    (X : G.Presentation P (H+T) g) (b : ℕ), P.ideal ^ b = ⊥ → ∀ L : ℝ, 0 < L →
    Tendsto (fun ε => p (IntegralSum.value (TestIntegral.regulated ε L)
      (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (wickOrder (H+T)) b)))
      (𝓝[>] 0) (𝓝 (p (G.wickAction φ P g hG hd L))) ∧
    Tendsto (fun ε => p (IntegralSum.value (TestIntegral.defect ε L)
      (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (masterOrder (H+T)) b)))
      (𝓝[>] 0) (𝓝 (p (G.wickDefect φ P g hG hd L)))
  ward : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
    (φ : TestField G.odd H T σ J) (L : ℝ), 0 < L →
    G.wickDefect φ P g hG hd L = -(coeff P.parity).lTensor _
      (G.wickAction φ P.extend (G.shiftCoupling P g (G.eta hd hG (signed H T P) g)) hG hd L)

/-- D1 through D3 hold for every coupling, with no equation on `g`. -/
theorem offShell : OffShell G hd hG P g where
  square := G.eta_square hd hG _ _
  functions := Quantum.differential_sq hd hG
  absolute _ _ _ _ _ hε L := IntegralSum.absolute _ hε L
  smallScale := by
    intro σ J _ _ _ φ N _ _ _ _ _ p
    exact G.wickAction_small φ P g hG hd p
  limits := by
    intro σ J _ _ _ φ N _ _ _ _ _ p X b hb L hL
    exact ⟨G.tendsto_wickAction φ P g hG hd X.word X.parity X.coeff hb X.degree_eq X.mem
      X.homogeneous X.presents hL p,
     G.tendsto_wickDefect φ P g hG hd X.word X.parity X.coeff hb X.degree_eq X.mem
      X.homogeneous X.presents hL p⟩
  ward φ _ hL := G.wickDefect_variation φ P g hG hd hL

/-- D4. Linear coordinates suffice, including for infinite-dimensional interactions. -/
theorem master_iff_linear (L : ℝ) (hL : 0 < L) :
    Master G hd hG P g L ↔ ∀ p, atPoint (signed H T P) g
      (differential G hd hG (linearFamily G p)) = 0 :=
  (G.wick_consistency P g hG hd L hL).symm.trans
    (linear_mc_iff (P := signed H T P) hd hG g).symm

/-- The heat and master limits for all linear tests, presentations and nilpotence bounds. -/
def Heat : Prop :=
  ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
    ∃ W : ℝ → Response σ R, ∀ {N : Type} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
      [IsTopologicalAddGroup N] [ContinuousSMul ℂ N] (p : Response σ R →ₗ[ℂ] N),
      Tendsto (fun L => p (W L)) (𝓝[>] 0) (𝓝 (p ((G.integratedClass φ).rTensor R g.val))) ∧
      ∀ (X : G.Presentation P (H + T) g) (b : ℕ), P.ideal ^ b = ⊥ →
        ∀ L : ℝ, 0 < L →
        Tendsto (fun ε => p (IntegralSum.value (TestIntegral.regulated ε L)
          (G.weightedExpansion φ P.hbar X.word X.parity X.coeff
            (wickOrder (H + T)) b))) (𝓝[>] 0) (𝓝 (p (W L))) ∧
        Tendsto (fun ε => p (IntegralSum.value (TestIntegral.defect ε L)
          (G.weightedExpansion φ P.hbar X.word X.parity X.coeff
            (masterOrder (H + T)) b))) (𝓝[>] 0) (𝓝 0)

/-- D5. The perturbed graph equation, the tangent kernel and the scalar jet test
are equivalent for an actual increment in a stable square-zero ideal. -/
theorem firstOrder (g : G.SpaceAt (signed H T P) (H + T)) (hg : G.eta hd hG (signed H T P) g = 0)
    (J : Infinitesimals (signed H T P)) (x : G.Direction J (H + T)) (L : ℝ) (hL : 0 < L) :
    (Master G hd hG P (G.perturb (P := signed H T P) g J x) L ↔ G.linearPart hd hG g J x = 0) ∧
    (G.linearPart hd hG g J x = 0 ↔
      ∀ p, jet G g J (differential G hd hG (linearFamily G p)) x = 0) := by
  have test : Master G hd hG P (G.perturb (P := signed H T P) g J x) L ↔
      G.linearPart hd hG g J x = 0 := by
    unfold Master
    rw [← G.wick_consistency P _ hG hd L hL, Subtype.ext_iff, Subtype.ext_iff,
      G.linearPart_at_zero hd hG g J hg]
    rfl
  refine ⟨test, test.symm.trans ?_⟩
  rw [master_iff_linear G hd hG P _ L hL]
  apply forall_congr'
  intro p
  rw [jet_apply, (linear_mc_iff (P := signed H T P) hd hG g).mpr hg p, sub_zero]

/- Changing ℏ commutes with adjoining an odd generator. Use equality here
because the new ℏ is defined using the algebra map into the extension. -/
private theorem signed_extend :
    (signed H T P).extend = signed H T P.extend := by
  have h : (signed H T P).extend.hbar = (signed H T P.extend).hbar :=
    map_smul (base P.parity) _ P.hbar
  unfold signed Parameters.withLoop Parameters.extend at h ⊢
  congr 1

private theorem same_zero {A B : Parameters R} (e : A = B)
    (x : G.SpaceAt A (H + T)) (y : G.SpaceAt B (H + T)) (h : x.val = y.val) :
    G.eta hd hG A x = 0 ↔ G.eta hd hG B y = 0 := by
  subst B
  rw [Subtype.ext h]

set_option maxHeartbeats 600000 in
/-- D5 with Wick signs, using one odd generator or their even product. -/
theorem bothParities (hg : G.eta hd hG (signed H T P) g = 0)
    (h : In G.odd H ⊗[ℂ] R) (L : ℝ) (hL : 0 < L) :
    (∀ ho : G.homogeneous P (H+T+1) h,
      Master G hd hG P.extend (G.oddPerturb P g h ho) L ↔
      G.differential hd hG (P := signed H T P) g h = 0) ∧
    (∀ he : G.homogeneous P (H+T) h,
      Master G hd hG P.extend.extend (G.dualPerturb P g h he) L ↔
      G.differential hd hG (P := signed H T P) g h = 0) := by
  let S := signed H T P
  have e : S.extend = signed H T P.extend := signed_extend P
  constructor
  · intro ho
    refine (G.wick_consistency P.extend _ hG hd L hL).symm.trans ?_
    refine (same_zero G hd hG e (G.oddPerturb S g h ho) (G.oddPerturb P g h ho) rfl).symm.trans ?_
    exact (G.consistency_at S.extend (G.oddPerturb S g h ho) hG hd L hL).trans
      (G.odd_consistency hd hG S g h hg ho L hL)
  · intro he
    have ee : S.extend.extend = signed H T P.extend.extend := by
      have h : S.extend.extend.hbar = (signed H T P.extend.extend).hbar :=
        (congrArg (base P.extend.parity)
          (map_smul (base P.parity) (PairingData.loopSign (H+T)) P.hbar)).trans
          (map_smul (base P.extend.parity) _ _)
      unfold S signed Parameters.withLoop Parameters.extend at h ⊢
      congr 1
    refine (G.wick_consistency P.extend.extend _ hG hd L hL).symm.trans ?_
    refine (same_zero G hd hG ee (G.dualPerturb S g h he) (G.dualPerturb P g h he) rfl).symm.trans ?_
    exact (G.consistency_at S.extend.extend (G.dualPerturb S g h he) hG hd L hL).trans
      (G.dual_consistency hd hG S g h hg he L hL)

/-- A bulk solution requires just the signed equation. All analytic and
algebraic consequences below are derived from it. -/
structure Solution : Prop where
  zero : G.eta hd hG (signed H T P) g = 0

/-- Construct a solution from the collision vector field. -/
theorem solve (hg : G.eta hd hG (signed H T P) g = 0) :
    Solution G hd hG P g := ⟨hg⟩

/-- Testing all fields at one positive scale also suffices. -/
theorem solution_iff (L : ℝ) (hL : 0 < L) :
    Solution G hd hG P g ↔ Master G hd hG P g L :=
  Iff.trans ⟨Solution.zero, solve G hd hG P g⟩ (G.wick_consistency P g hG hd L hL)

namespace Solution

variable {G hd hG P} {g : G.SpaceAt (signed H T P) (H+T)}

/-- In particular the Ward identity holds at the solution. -/
theorem identities (_s : Solution G hd hG P g) : OffShell G hd hG P g :=
  offShell G hd hG P g

variable (s : Solution G hd hG P g)
include s

/-- **Existence** (D2, D4). On every test field the regulated sums have a limit at every scale
without counterterms, it tends to the integral of `g` at small scales, and the left side of the
regulated master equation tends to zero. -/
theorem heat : Heat G P g := fun _ _ _ _ _ φ => G.existence P hG hd g s.zero φ

/-- **The master equation** on all test fields, at every scale `L > 0` (D4). -/
theorem master (L : ℝ) (hL : 0 < L) : Master G hd hG P g L :=
  (solution_iff G hd hG P g L hL).mp s

/-- **The differential on interactions squares to zero** (D5). -/
theorem square : (G.differential hd hG (P := signed H T P) g)^2 = 0 :=
  G.differential_sq hd hG _ s.zero

/-- The differential of every natural function of the couplings vanishes at a solution. -/
theorem scalars (F : Quantum.Family G) :
    atPoint (signed H T P) g (differential G hd hG F) = 0 :=
  (differential_mc_iff (P := signed H T P) hd hG g).mpr s.zero F

/-- A perturbation in a square-zero ideal solves the master equation at one scale if and only if
it is closed, and scalar functions detect this (D5). -/
theorem tangent (J : Infinitesimals (signed H T P)) (x : G.Direction J (H+T))
    (L : ℝ) (hL : 0 < L) :
    (Master G hd hG P (G.perturb (P := signed H T P) g J x) L ↔ G.linearPart hd hG g J x = 0) ∧
    (G.linearPart hd hG g J x = 0 ↔
      ∀ p, jet G g J (differential G hd hG (linearFamily G p)) x = 0) :=
  firstOrder G hd hG P g s.zero J x L hL

/-- At a solution the first jet of the right derivative of `F` along `x` is the jet of `F` along the
linear part of eta at `x`. -/
theorem jets (J : Infinitesimals (signed H T P)) (F : Quantum.Family G) (x : G.Direction J (H+T)) :
    jet G g J (rightD G hd hG F) x = oppositeJet G g J F (G.linearPart hd hG g J x) :=
  jet_right G hd hG (P := signed H T P) g J F s.zero x

/-- Inserting an interaction in the right derivative of `F` is inserting its differential in `F`. -/
theorem insertion (F : Quantum.Family G) (a : In G.odd H ⊗[ℂ] R) :
    Quantum.insertion G (P := signed H T P) g a (rightD G hd hG F) =
      Quantum.insertion G (P := signed H T P) g (G.differential hd hG (P := signed H T P) g a) F :=
  insertion_right G hd hG (P := signed H T P) g F a s.zero

end Solution

/-- D4 directly on the regulated sum. One presentation, one valid bound and
one positive scale suffice. Scalar observations separate the response space. -/
theorem solution_iff_regulated (X : G.Presentation P (H+T) g) (b : ℕ) (hb : P.ideal ^ b = ⊥)
    (L : ℝ) (hL : 0 < L) :
    Solution G hd hG P g ↔
      ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
        (φ : TestField G.odd H T σ J) (p : Response σ R →ₗ[ℂ] ℂ),
        Tendsto (fun ε => p (IntegralSum.value (TestIntegral.defect ε L)
          (G.weightedExpansion φ P.hbar X.word X.parity X.coeff (masterOrder (H+T)) b)))
          (𝓝[>] 0) (𝓝 0) := by
  rw [solution_iff G hd hG P g L hL]
  have limits := offShell G hd hG P g
  constructor
  · intro master σ J _ _ _ φ p
    have h := (limits.limits φ p X b hb L hL).2
    rwa [master φ, map_zero] at h
  · intro test σ J _ _ _ φ
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_
    exact tendsto_nhds_unique (limits.limits φ p X b hb L hL).2 (test φ p)

/-- The simultaneous heat and master limits characterize the signed solution.
No presentation or nilpotence bound needs to be supplied. -/
theorem solution_iff_heat : Solution G hd hG P g ↔ Heat G P g := by
  refine ⟨Solution.heat, fun heat => ?_⟩
  obtain ⟨X⟩ := G.presentation_exists P (H+T) g
  apply (solution_iff_regulated G hd hG P g X P.bound P.nil 1 one_pos).mpr
  intro σ J _ _ _ φ p
  obtain ⟨W, hW⟩ := heat φ
  exact ((hW p).2 X P.bound P.nil 1 one_pos).2

end HTProof.Bulk

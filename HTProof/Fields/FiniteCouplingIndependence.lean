module

public import HTProof.Fields.FiniteCouplingBound
public import HTProof.Fields.IntrinsicWickNatural
public import HTProof.Fields.PolynomialParameter

/-!
# The sums over graphs depend only on the couplings

Layer F, for statement D12 of `SPEC.md`. A coupling on the defect which need not be small is given
by a family of words with coefficients, and the sums over graphs are defined for families. This file
proves that the action, the anomaly and the vector field do not depend on the choice of the family
(`Finite.GraphSum.independent`, with `Finite.action_graphSum`, `Finite.anomaly_graphSum` and
`Finite.eta_graphSum`), and that they commute with morphisms of parameter algebras
(`Finite.GraphSum.value_natural`).

For small couplings this belongs to statement D8. The general case follows by interpolation. Let
the families `y` and `y'` present the same coupling `δ` on the defect. Over the polynomials in a
variable `ζ` the same words with the coefficients multiplied by `ζ` present the coupling `ζ δ`
(`Family.multiple`). For every nilpotent value of `ζ` all coefficients are nilpotent, so `ζ y` and
`ζ y'` are presentations of one small coupling, and their sums agree. An element with coefficients
in `R[ζ]` is zero if it is zero for all nilpotent values of `ζ`. So the sums agree over `R[ζ]`, and
one can put `ζ = 1`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData Polynomial
open Quantum (Change transport)
open scoped Classical

section Multiple

variable {ν R V : Type} {H : ℕ} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R}
  {Q : Parameters V}

/-- **The family `ζ y`** over the polynomials in `ζ`: all coefficients are multiplied by `ζ`. -/
def Family.multiple (y : Family ν H R) : Family ν H R[X] := y.map (monomial 1)

theorem Family.multiple_one (y : Family ν H R) : y.multiple.map P.atOne.alg = y :=
  congrArg (Family.mk _ _ _ _) (funext fun _ => P.atOne_monomial _ _)

/-- For a value of `ζ` in the ideal all coefficients of `ζ y` are in the ideal. -/
theorem Family.multiple_small (y : Family ν H R) (f : Change P Q) {x : V} (hx : Q.parity x = x)
    (hm : x ∈ Q.ideal) : (y.multiple.map (P.specialize f x hx).alg).Small Q := fun i => by
  change (P.specialize f x hx).alg (monomial 1 (y.coeff i)) ∈ Q.ideal
  rw [P.specialize_monomial, pow_one]
  exact Ideal.mul_mem_left _ _ hm

/-- A family with constant coefficients does not depend on the value of `ζ`. -/
theorem Family.map_constants (b : Family ν H R) (f : Change P Q) (x : V) (hx : Q.parity x = x) :
    (b.map P.constants.alg).map (P.specialize f x hx).alg = b.map f.alg :=
  congrArg b.map (funext (P.specialize_C f x hx))

end Multiple

namespace Defect.Intrinsic

variable {ι κ σ J R V M : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] [AddCommGroup M] [Module ℂ M]
  {P : Parameters R} {Q : Parameters V} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- If `y` presents `δ`, then `ζ y` presents `ζ δ`. -/
theorem Presents.multiple {y : Family (Label ι κ r) h R} {δ : Local G.odd A r ⊗[ℂ] R}
    (hy : Presents G A P y δ) :
    Presents G A P.polynomial y.multiple (((monomial 1).restrictScalars ℂ).lTensor _ δ) :=
  ⟨fun i => ⟨(hy.homogeneous i).1, (map_monomial _).trans
      ((congrArg _ (hy.homogeneous i).2).trans (smul_monomial _ _ _).symm)⟩,
    fun i => (hy.small i).imp_left fun hi m => by
      change (monomial 1 (y.coeff i)).coeff m ∈ P.ideal
      rw [coeff_monomial, Finsupp.single_apply]
      split_ifs
      exacts [hi, zero_mem _],
    (y.value_map ((monomial 1).restrictScalars ℂ)).trans (congrArg _ hy.value_eq)⟩

namespace Finite

section GraphSum

variable (S : ∀ {V : Type} [Ring V] [Algebra ℂ V], V → Family ι (h+r) V →
  Family (Label ι κ r) h V → ℕ → M ⊗[ℂ] V)

variable (G A) in
/-- **The properties of the sums over graphs which make them functions of the couplings.** The sums
`S ħ b y N` are defined for families of words with coefficients in any algebra. They commute with
homomorphisms of the coefficients. They do not depend on `N` for `N ≥ vertexBound`. For
presentations of small couplings they depend only on the couplings. -/
structure GraphSum : Prop where
  natural : ∀ {V W : Type} [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] (u : V →ₐ[ℂ] W) (ℏ : V)
    (b : Family ι (h+r) V) (y : Family (Label ι κ r) h V) (N : ℕ),
    u.toLinearMap.lTensor M (S ℏ b y N) = S (u ℏ) (b.map u) (y.map u) N
  stable : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} {b : Family ι (h+r) V}
    {y : Family (Label ι κ r) h V} {N N' : ℕ} (ℏ : V), b.Small Q → SmallOnDefect Q y →
    vertexBound Q b ≤ N → N ≤ N' → S ℏ b y N' = S ℏ b y N
  small : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} {g : G.SpaceAt Q (h+r+(t+s))}
    {δ : Coupling G.odd A Q r} {N : ℕ} (B B' : Presentation G Q (h+r+(t+s)) g)
    (Y Y' : Presentation (theory G.odd A r) Q (h+t) δ), Q.bound ≤ N →
    S Q.hbar (.ofPresentation B) (.ofPresentation Y) N =
      S Q.hbar (.ofPresentation B') (.ofPresentation Y') N

/-- The value of a sum over graphs at a pair of couplings, with chosen presentations. -/
def valueAt (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) : M ⊗[ℂ] R :=
  let B := Classical.choice (presentation_exists G P _ g)
  S P.hbar (.ofPresentation B) δ.prop.choose (vertexBound P (.ofPresentation B))

variable {S} (hS : GraphSum G A S)

include hS

/-- **The sum depends only on the couplings**, not on their presentations by words. -/
theorem GraphSum.independent {g : G.SpaceAt P (h+r+(t+s))} {δ : Local G.odd A r ⊗[ℂ] R}
    (B B' : Presentation G P (h+r+(t+s)) g) {y y' : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ) (hy' : Presents G A P y' δ) {N N' : ℕ}
    (hN : vertexBound P (.ofPresentation B) ≤ N) (hN' : vertexBound P (.ofPresentation B') ≤ N') :
    S P.hbar (.ofPresentation B) y N = S P.hbar (.ofPresentation B') y' N' := by
  let b := (Family.ofPresentation B).map P.constants.alg
  let b' := (Family.ofPresentation B').map P.constants.alg
  have hb : b.Small P.polynomial := fun i => P.constants.ideal _ (B.mem i)
  have hb' : b'.Small P.polynomial := fun i => P.constants.ideal _ (B'.mem i)
  -- the sums agree over the polynomials
  have h1 : S P.polynomial.hbar b y.multiple N = S P.polynomial.hbar b' y'.multiple N' := by
    refine sub_eq_zero.mp (P.polynomial_separate _ fun Q f x hx hQ => ?_)
    have hu := hy.multiple.map (P.specialize f x hx)
    have hu' := hy'.multiple.map (P.specialize f x hx)
    have h2 := y.multiple_small f hx hQ
    let ε : Coupling G.odd A Q r := ⟨_, hu.mem h2⟩
    rw [map_sub, sub_eq_zero,
      ← hS.stable _ hb hy.multiple.small hN ((le_max_left N N').trans (le_max_left _ Q.bound)),
      ← hS.stable _ hb' hy'.multiple.small hN' ((le_max_right N N').trans (le_max_left _ Q.bound)),
      hS.natural, hS.natural, Family.map_constants, Family.map_constants,
      (P.specialize f x hx).hbar]
    exact hS.small (δ := ε) (B.transport f) (B'.transport f)
      (Family.presentation hu.homogeneous h2 hu.value_eq)
      (Family.presentation hu'.homogeneous (y'.multiple_small f hx hQ) hu'.value_eq)
      (le_max_right _ _)
  -- the value at one
  have h2 (c : Family ι (h+r) R) : (c.map P.constants.alg).map P.atOne.alg = c :=
    c.map_constants (Deformation.identity P) 1 _
  have h3 := congrArg (P.atOne.alg.toLinearMap.lTensor M) h1
  rwa [hS.natural, hS.natural, P.atOne.hbar, Family.multiple_one, Family.multiple_one, h2, h2]
    at h3

/-- The value can be computed from any presentations of the couplings. -/
theorem GraphSum.value_eq {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}
    (B : Presentation G P (h+r+(t+s)) g) {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ.val) {N : ℕ} (hN : vertexBound P (.ofPresentation B) ≤ N) :
    valueAt S g δ = S P.hbar (.ofPresentation B) y N :=
  hS.independent _ B δ.prop.choose_spec hy le_rfl hN

/-- **The value commutes with morphisms of parameter algebras.** -/
theorem GraphSum.value_natural (f : Change P Q) (g : G.SpaceAt P (h+r+(t+s)))
    (δ : FiniteCoupling G A P) : f.alg.toLinearMap.lTensor M (valueAt S g δ) =
      valueAt S (transport G f g) (δ.transport f) := by
  obtain ⟨B⟩ := presentation_exists G P _ g
  obtain ⟨y, hy⟩ := δ.prop
  rw [hS.value_eq B hy (le_max_left _ (vertexBound Q (.ofPresentation (B.transport f)))),
    hS.natural, f.hbar]
  exact (hS.value_eq (B.transport f) (hy.map f) (le_max_right _ _)).symm

end GraphSum

section Sums

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

include hG hA hd hc in
/-- The action is a function of the couplings. -/
theorem action_graphSum {L : ℝ} (hL : 0 < L) :
    GraphSum G A fun ℏ b y N => action φ ψ ℏ b y N L where
  natural u ℏ b y N := action_map φ ψ ℏ b y u N L
  stable ℏ hb hy hN hN' := action_stable φ ψ ℏ hb hy hN hN' hc L
  small B B' Y Y' hN := by
    rw [action_presentation φ ψ B Y hG hA hd hc hN hL,
      action_presentation φ ψ B' Y' hG hA hd hc hN hL]
    exact wickAction_independent φ ψ B B' Y Y' hG hA hd hc hL

include hG hA hd hc in
/-- The anomaly is a function of the couplings. For small couplings it is the variation of the
action along the vector field, and this does not contain the presentations. -/
theorem anomaly_graphSum {L : ℝ} (hL : 0 < L) :
    GraphSum G A fun ℏ b y N => anomaly φ ψ ℏ b y N L where
  natural u ℏ b y N := anomaly_map φ ψ ℏ b y u N L
  stable ℏ hb hy hN hN' := anomaly_stable φ ψ ℏ hb hy hN hN' hc hL
  small B B' Y Y' hN := by
    rw [anomaly_presentation φ ψ B Y hG hA hd hc hN hL,
      anomaly_presentation φ ψ B' Y' hG hA hd hc hN hL,
      wickAnomaly_variation hG hA hd hc B Y φ ψ hL, wickAnomaly_variation hG hA hd hc B' Y' φ ψ hL]

include hA in
/-- The vector field on the coupling of the defect is a function of the couplings. -/
theorem eta_graphSum : GraphSum G A fun ℏ b y N => eta (G := G) (A := A) ℏ b y hd hc N where
  natural u ℏ b y N := eta_map ℏ b y u hd hc N
  stable ℏ hb hy hN hN' := eta_stable ℏ hb hy hN hN' hd hc
  small B B' Y Y' hN := by
    rw [eta_presentation B Y hA hd hc hN, eta_presentation B' Y' hA hd hc hN,
      defectEta_independent B Y hA hd hc B' Y']

end Sums
end Finite

end Defect.Intrinsic
end HTProof.Pairing
end

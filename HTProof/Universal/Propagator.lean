module

public import HTProof.Analysis.Grassmann
public import HTProof.Analysis.Berezin
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
/-!
# The mixed propagator and statement U0

Layer U of `SPEC.md`, section 1. No field appears here.

Spacetime is `ℂ^H × ℝ^T`. The mixed propagator is a form on spacetime times the Schwinger time,
in the differentials `dx̄^a`, `dx^ℝ_b` and `dt`:

  `𝒫(x; t) = π^(-T/2) · exp(-s·s - x·y) · ∏ₐ dy^a · ∏_b ds^b`,  `y = x̄ / t`,  `s = x^ℝ / √t`.

Statements U0(a), U0(b) and the first equation of U0(c) are stated as propositions `U0a`, `U0b`,
`U0c`. They are definitions of statements, not theorems: nothing in this file proves them.
-/

@[expose] public section

namespace HTProof

open Complex

/-- Spacetime `ℂ^H × ℝ^T`, the holomorphic coordinates first. -/
abbrev Space (H T : ℕ) : Type := (Fin H → ℂ) × (Fin T → ℝ)

/-- Spacetime together with a Schwinger time. -/
abbrev SpaceTime (H T : ℕ) : Type := Space H T × ℝ

/-- The odd generators of forms on `SpaceTime H T`: first the `dx̄^a`, then the `dx^ℝ_b`,
then `dt`. The order is the order of the monomial basis. -/
abbrev Dir (H T : ℕ) : Type := (Fin H ⊕ₗ Fin T) ⊕ₗ Unit

namespace Dir

variable {H T : ℕ}

/-- The generator `dx̄^a`. -/
def bar (a : Fin H) : Dir H T := Sum.inlₗ (Sum.inlₗ a)

/-- The generator `dx^ℝ_b`. -/
def real (b : Fin T) : Dir H T := Sum.inlₗ (Sum.inrₗ b)

/-- The generator `dt`. -/
def time : Dir H T := Sum.inrₗ ()

/-- The generators of spacetime: all but `dt`. -/
def space : Finset (Dir H T) := Finset.univ.erase time

/-- The generators of spacetime as a list, in their order: the `dx̄^a`, then the `dx^ℝ_b`. -/
def spaceList : List (Dir H T) := List.ofFn bar ++ List.ofFn real

end Dir

/-- The frame of `SpaceTime H T`: `dx̄^a` goes with the antiholomorphic derivative
`∂/∂x̄^a = (∂/∂Re x^a + i ∂/∂Im x^a)/2`, `dx^ℝ_b` with `∂/∂x^ℝ_b`, and `dt` with `∂/∂t`. -/
noncomputable def frame (H T : ℕ) : Frame (SpaceTime H T) (Dir H T) where
  re j := match ofLex j with
    | Sum.inl i => match ofLex i with
      | Sum.inl a => ((Pi.single a (1 / 2 : ℂ), 0), 0)
      | Sum.inr b => ((0, Pi.single b (1 : ℝ)), 0)
    | Sum.inr _ => ((0, 0), 1)
  im j := match ofLex j with
    | Sum.inl i => match ofLex i with
      | Sum.inl a => ((Pi.single a (I / 2 : ℂ), 0), 0)
      | Sum.inr _ => 0
    | Sum.inr _ => 0

variable {H T : ℕ}

/-- The function `y^a = x̄^a / t`. -/
noncomputable def yCoord (a : Fin H) (p : SpaceTime H T) : ℂ :=
  (starRingEnd ℂ) (p.1.1 a) / (p.2 : ℂ)

/-- The function `s^b = x^ℝ_b / √t`. -/
noncomputable def sCoord (b : Fin T) (p : SpaceTime H T) : ℂ :=
  ((p.1.2 b / Real.sqrt p.2 : ℝ) : ℂ)

/-- The form `dy^a = dx̄^a / t - x̄^a dt / t²`. -/
noncomputable def dy (a : Fin H) : Form (SpaceTime H T) (Dir H T) := fun p =>
  (p.2 : ℂ)⁻¹ • Grassmann.θ (Dir.bar a)
    - ((starRingEnd ℂ) (p.1.1 a) / (p.2 : ℂ) ^ 2) • Grassmann.θ Dir.time

/-- The form `ds^b = dx^ℝ_b / √t - x^ℝ_b dt / (2 t √t)`. -/
noncomputable def ds (b : Fin T) : Form (SpaceTime H T) (Dir H T) := fun p =>
  (((Real.sqrt p.2)⁻¹ : ℝ) : ℂ) • Grassmann.θ (Dir.real b)
    - ((p.1.2 b / (2 * p.2 * Real.sqrt p.2) : ℝ) : ℂ) • Grassmann.θ Dir.time

/-- The scalar factor `π^(-T/2) · exp(-s·s - x·y)` of the mixed propagator. -/
noncomputable def propagatorWeight (p : SpaceTime H T) : ℂ :=
  ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ)
    * exp (-(∑ b, sCoord b p ^ 2) - ∑ a, p.1.1 a * yCoord a p)

/-- The mixed propagator `𝒫`. The factors `dy^a` come first, in the order of `a`, then the
factors `ds^b`, in the order of `b`. -/
noncomputable def propagator : Form (SpaceTime H T) (Dir H T) := fun p =>
  propagatorWeight p
    • ((List.ofFn fun a => dy a p).prod * (List.ofFn fun b => ds b p).prod)

/-- The form `p_t` of the decomposition `𝒫 = K_t + dt ∧ p_t`: the contraction of `𝒫` with
`dt`. -/
noncomputable def propagatorP : Form (SpaceTime H T) (Dir H T) := fun p =>
  Grassmann.contract Dir.time (propagator p)

/-- The form `K_t` of the decomposition `𝒫 = K_t + dt ∧ p_t`. -/
noncomputable def propagatorK : Form (SpaceTime H T) (Dir H T) := fun p =>
  propagator p - Grassmann.θ Dir.time * propagatorP p

/-- The density of `K_t` on spacetime: the Berezin integral of `K_t` over the generators of
spacetime, in the order `dx̄^a` then `dx^ℝ_b`. Berezin integration gives one on
`∏ₐ dx̄^a ∏_b dx^ℝ_b`. -/
noncomputable def heatDensity (t : ℝ) (x : Space H T) : ℂ :=
  Grassmann.scalar (Grassmann.berezin Dir.spaceList (propagatorK (x, t)))

/-- `∫_X dvol K_t f`. The factor `π^(-H)` is the normalization of `dvol` and of the
orientation of `SPEC.md`, section 1, in terms of the Lebesgue measure. -/
noncomputable def heatIntegral (t : ℝ) (f : Space H T → ℂ) : ℂ :=
  ((Real.pi ^ (-(H : ℝ)) : ℝ) : ℂ) * ∫ x, f x * heatDensity t x

/-- Statement U0(a): the mixed propagator is closed for the differential in all the
generators, `(𝐝 + dt ∂_t) 𝒫 = 0`, at positive Schwinger time. -/
def U0a (H T : ℕ) : Prop :=
  ∀ p : SpaceTime H T, 0 < p.2 → Form.d (frame H T) propagator p = 0

/-- Statement U0(b): `∫_X dvol K_t = 1` for every `t > 0`, and `∫_X dvol K_t f → f 0` as
`t → 0` for bounded continuous `f`. -/
def U0b (H T : ℕ) : Prop :=
  (∀ t : ℝ, 0 < t → heatIntegral (H := H) (T := T) t (fun _ => 1) = 1) ∧
    ∀ f : Space H T → ℂ, Continuous f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      Filter.Tendsto (fun t => heatIntegral t f) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))

/-- The first equation of statement U0(c): `𝐝 p_t = ∂_t K_t` at positive Schwinger time, where `𝐝`
is the differential in the generators of spacetime. -/
def U0c (H T : ℕ) : Prop :=
  ∀ p : SpaceTime H T, 0 < p.2 →
    Form.dOn (frame H T) Dir.space propagatorP p
      = Form.mapCoeff ((frame H T).deriv Dir.time) propagatorK p

end HTProof

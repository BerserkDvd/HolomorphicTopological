module

public import HTProof.Analysis.BerezinProducts
public import HTProof.Analysis.HalfLinePowers
public import HTProof.Universal.PropagatorHeat
public import HTProof.Universal.PropagatorRadial

/-!
# The propagator integrated over a defect

Layer U, for statement D21 of `SPEC.md`. No field appears here. The bulk is `ℂ^(h+r) × ℝ^(t+s)`. The
defect `ℂ^h × ℝ^t` is where the last `r` complex and the last `s` real coordinates vanish. For a
point `y` of the defect and a point `n = (z, u)` of the space `ℂ^r × ℝ^s` of the normal directions
let `(y, n)` be the point of the bulk with these coordinates (`joinPoint`). The bulk, the defect and
the space of the normal directions have mixed propagators `𝒫 = K_τ + dτ ∧ p_τ`, as in section 1 of
`SPEC.md`.

**One time.** The mixed propagator of the bulk at `(y, n)` is `(-1)^(r t)` times the product of the
mixed propagators of the defect at `y` and of the normal directions at `n`, all at the same time
(`propagator_joinPoint`). Integrate it over the differentials along the defect, first those of the
complex coordinates and then those of the real ones (`tangentList`). Then the first factor becomes
the density of the heat kernel of the defect (`berezin_spaceList`), and the integral of this density
over the defect is one, by U0(b). So the form `p_τ` of the bulk, integrated over the defect, is
`(-1)^(h+t+rt)` times the form `p_τ` of the normal directions (`integral_defect`).

**All times.** The integral of the form `p_τ` of the normal directions over all times is

  `ω(n) = π^(-s/2) Γ(r + s/2) (|z|² + |u|²)^(-(r + s/2)) ρ(n)`

(`normalForm`, `integral_normalForm`). Here `ρ(n)` is minus the contraction of `∏_a dz̄_a ∏_b du_b`
with the vector field `∑_a z̄_a ∂/∂z̄_a + ½ ∑_b u_b ∂/∂u_b` (`radialForm`). Hence the form `p_τ` of
the bulk, integrated over the defect and over all times, is `(-1)^(h+t+rt) ω` (`integral_source`).
This integral converges absolutely (`integrable_source`), so one can also integrate over the times
first (`integral_normalForm_joinPoint`).

This is the background made by a constant source on the defect. Up to a constant factor, and with
the real coordinates `x = √2 u`, `ω` is the generalized Bochner–Martinelli kernel of Wang–Williams
(arXiv:2407.08667v3, Definition 3.3). That it is the limit of the heat kernel propagators is their
Proposition 3.6, and for `s = 0` Lemma 3.7 of Williams (arXiv:1809.02661). This comparison is not
formalized. In the lowest codimensions `ω` is

* `-½ sign u` for `(r, s) = (0, 1)` (`normalForm_wall`),
* `-1/z` for `(r, s) = (1, 0)` (`normalForm_pole`),
* `(½ u dz̄ - z̄ du) / (2 (|z|² + u²)^(3/2))` for `(r, s) = (1, 1)` (`normalForm_monopole`).

By U0(c) one has `𝐝 p_τ = ∂_τ K_τ`, so the differential of `ω`, as a distribution, is minus the
delta function at `n = 0`. This paragraph is not formalized.
-/

@[expose] public section
noncomputable section

namespace HTProof

open Complex Grassmann MeasureTheory
open scoped Real

/-! ### The mixed propagator of a product -/

/-- The mixed propagator, integrated over all differentials of spacetime, is the density of the heat
kernel. -/
theorem berezin_spaceList {H T : ℕ} (x : Space H T) (τ : ℝ) :
    berezin Dir.spaceList (propagator (x, τ)) = heatDensity τ x • 1 := by
  let c : Dir H T → ℂ := Sum.elim (Sum.elim (fun _ => (τ : ℂ)⁻¹) fun _ => (((√τ)⁻¹ : ℝ) : ℂ)) 0
  let e : Dir H T → ℂ := Sum.elim (Sum.elim (fun a => (starRingEnd ℂ) (x.1 a) / (τ : ℂ) ^ 2)
    fun b => ((x.2 b / (2 * τ * √τ) : ℝ) : ℂ)) 0
  have h1 : (Dir.spaceList.map fun i => c i • θ i - e i • θ Dir.time).prod =
      (List.ofFn fun a => dy a (x, τ)).prod * (List.ofFn fun b => ds b (x, τ)).prod := by
    rw [Dir.spaceList, List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn]
    rfl
  have h2 : (Dir.spaceList.map c).prod = (τ : ℂ)⁻¹ ^ H * (((√τ)⁻¹ : ℝ) : ℂ) ^ T := by
    rw [Dir.spaceList, List.map_append, List.prod_append, List.map_ofFn, List.map_ofFn,
      List.prod_ofFn, List.prod_ofFn]
    exact congrArg₂ (· * ·) (Fin.prod_const _ _) (Fin.prod_const _ _)
  have h3 : Dir.time ∉ (Dir.spaceList : List (Dir H T)) := by
    simp [Dir.spaceList, Dir.bar, Dir.real, Dir.time]
  rw [propagator, map_smul, ← h1, berezin_prod_sub spaceList_nodup h3, h2, heatDensity_eq,
    smul_smul, mul_assoc]

variable {h t r s : ℕ}

/-- The point of the bulk with the coordinates `y` along the defect and `n` normal to it. -/
def joinPoint (y : Space h t) (n : Space r s) : Space (h+r) (t+s) :=
  (Fin.append y.1 n.1, Fin.append y.2 n.2)

variable (h t r s) in
/-- The differentials along the defect, in their order. -/
def tangentList : List (Dir (h+r) (t+s)) :=
  List.ofFn (fun a : Fin h => Dir.bar (Fin.castAdd r a)) ++
    List.ofFn fun b : Fin t => Dir.real (Fin.castAdd s b)

variable (h t r s) in
/-- The generators of the forms on the defect and the time, as generators of the forms on the bulk
and the time. -/
def tangentDir : Dir h t → Dir (h+r) (t+s)
  | .inlₗ (.inlₗ a) => Dir.bar (Fin.castAdd r a)
  | .inlₗ (.inrₗ b) => Dir.real (Fin.castAdd s b)
  | .inrₗ _ => Dir.time

variable (h t r s) in
/-- The generators of the forms on the normal directions and the time, as generators of the forms on
the bulk and the time. -/
def normalDir : Dir r s → Dir (h+r) (t+s)
  | .inlₗ (.inlₗ a) => Dir.bar (Fin.natAdd h a)
  | .inlₗ (.inrₗ b) => Dir.real (Fin.natAdd t b)
  | .inrₗ _ => Dir.time

theorem tangentDir_injective : Function.Injective (tangentDir h t r s) := by
  rintro ((a | b) | _) ((a' | b') | _) h1 <;>
    simp_all [tangentDir, Dir.bar, Dir.real, Dir.time, Sum.inlₗ, Sum.inrₗ] <;> rfl

theorem normalDir_injective : Function.Injective (normalDir h t r s) := by
  rintro ((a | b) | _) ((a' | b') | _) h1 <;>
    simp_all [normalDir, Dir.bar, Dir.real, Dir.time, Sum.inlₗ, Sum.inrₗ] <;> rfl

theorem tangentList_eq : tangentList h t r s = Dir.spaceList.map (tangentDir h t r s) := by
  rw [Dir.spaceList, List.map_append, List.map_ofFn, List.map_ofFn]
  rfl

/-- The normal directions and the time are not directions along the defect. -/
theorem normalDir_notMem (i : Dir r s) : normalDir h t r s i ∉ tangentList h t r s := by
  have h1 (m k : ℕ) (i : Fin m) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd m j := by
    simp [Fin.ext_iff]; omega
  rcases i with ((a | b) | _) <;>
    simp [tangentList, normalDir, Dir.bar, Dir.real, Dir.time, Sum.inlₗ, Sum.inrₗ, h1]

/-- The scalar factor of the mixed propagator of a product. -/
theorem propagatorWeight_joinPoint (y : Space h t) (n : Space r s) (τ : ℝ) :
    propagatorWeight (joinPoint y n, τ) = propagatorWeight (y, τ) * propagatorWeight (n, τ) := by
  have h1 : π ^ (-((t + s : ℕ) : ℝ) / 2) = π ^ (-(t : ℝ) / 2) * π ^ (-(s : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    push_cast
    ring
  simp only [propagatorWeight, Fin.sum_univ_add, sCoord, yCoord, joinPoint, Fin.append_left,
    Fin.append_right]
  rw [h1, ofReal_mul, mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

/-- **The mixed propagator of a product** is the product of the mixed propagators of the factors, up
to a sign. The `r` one-forms `dy` of the second factor move past the `t` one-forms `ds` of the first
one. -/
theorem propagator_joinPoint (y : Space h t) (n : Space r s) (τ : ℝ) :
    propagator (joinPoint y n, τ) = (-1 : ℂ) ^ (r * t) •
      (ext (tangentDir h t r s) (propagator (y, τ)) *
        ext (normalDir h t r s) (propagator (n, τ))) := by
  have h1 {m k : ℕ} (f : Fin (m+k) → Grassmann (Dir (h+r) (t+s))) : (List.ofFn f).prod =
      (List.ofFn fun i => f (Fin.castAdd k i)).prod *
        (List.ofFn fun j => f (Fin.natAdd m j)).prod := by
    rw [List.ofFn_add, List.prod_append]
    rfl
  simp only [propagator, propagatorWeight_joinPoint]
  simp only [dy, ds, h1, joinPoint, Fin.append_left, Fin.append_right, map_smul, map_mul, map_sub,
    map_list_prod, List.map_ofFn, Function.comp_def, ext_θ tangentDir_injective,
    ext_θ normalDir_injective]
  rw [smul_mul_smul_comm, smul_comm, mul_assoc (List.prod _), ← mul_assoc _ _ (List.prod _),
    prod_ofFn_comm (fun _ => smul_θ_sub_smul_θ _ _ _ _) fun _ => smul_θ_sub_smul_θ _ _ _ _,
    smul_mul_assoc, mul_smul_comm, mul_assoc (List.prod _) (List.prod _),
    mul_assoc (List.prod _) (List.prod _)]
  rfl

/-! ### The integral over the defect -/

/-- The mixed propagator, integrated over the differentials along the defect, is the density of the
heat kernel of the defect times the mixed propagator of the normal directions, up to a sign. -/
theorem berezin_propagator (y : Space h t) (n : Space r s) (τ : ℝ) :
    berezin (tangentList h t r s) (propagator (joinPoint y n, τ)) =
      ((-1 : ℂ) ^ (r * t) * heatDensity τ y) • ext (normalDir h t r s) (propagator (n, τ)) := by
  rw [propagator_joinPoint, map_smul, berezin_mul_right fun j hj => contract_ext
    (fun i hi => normalDir_notMem i (hi ▸ hj)) _, tangentList_eq, berezin_ext tangentDir_injective,
    berezin_spaceList, map_smul, map_one, smul_mul_assoc, one_mul, smul_smul]

/-- The same for the form `p_τ`. The contraction with `dτ` passes the `h + t` differentials along
the defect. -/
theorem berezin_propagatorP (y : Space h t) (n : Space r s) (τ : ℝ) :
    berezin (tangentList h t r s) (propagatorP (joinPoint y n, τ)) =
      ((-1 : ℂ) ^ (h + t + r * t) * heatDensity τ y) •
        ext (normalDir h t r s) (propagatorP (n, τ)) := by
  have h1 : (tangentList h t r s).length = h + t := by simp [tangentList]
  rw [propagatorP, berezin_contract, berezin_propagator, map_smul, smul_smul, h1, ← mul_assoc,
    ← pow_add]
  exact congrArg _ (contract_ext_same normalDir_injective Dir.time _)

/-- **The propagator integrated over the defect** is the propagator of the normal directions, up to
a sign. The factor `π^(-h)` is the normalization of the integral over `ℂ^h` in `SPEC.md`, section 1,
in terms of the Lebesgue measure. The equation is stated for any linear function `F` of the forms,
for example a coefficient. -/
theorem integral_defect (F : Grassmann (Dir (h+r) (t+s)) →ₗ[ℂ] ℂ) (n : Space r s) {τ : ℝ}
    (hτ : 0 < τ) : ((π ^ (-(h : ℝ)) : ℝ) : ℂ) * ∫ y : Space h t,
      F (berezin (tangentList h t r s) (propagatorP (joinPoint y n, τ))) =
        (-1 : ℂ) ^ (h + t + r * t) * F (ext (normalDir h t r s) (propagatorP (n, τ))) := by
  have h1 := heatIntegral_one (H := h) (T := t) hτ
  simp only [heatIntegral, one_mul] at h1
  simp only [berezin_propagatorP, map_smul, smul_eq_mul, integral_mul_const, integral_const_mul]
  rw [← mul_assoc, mul_left_comm, h1, mul_one]

/-! ### The integral over the times -/

/-- The spatial factor of the form `p_τ` vanishes at the origin. -/
theorem radialForm_zero {H T : ℕ} : radialForm (0 : Space H T) = 0 := by
  have h1 : radialLinear (0 : Space H T) = fun _ => 0 * 0 := by
    funext i
    cases i <;> simp [radialLinear]
  rw [radialForm, h1, timeCoeff_scale, zero_smul]

/-- **The background of a source**: the form `∫_0^∞ p_τ dτ` on the normal directions. -/
def normalForm (n : Space r s) : Grassmann (Dir r s) :=
  ((π ^ (-(s : ℝ) / 2) * Real.Gamma (r + s / 2) * Space.esq n ^ (-((r : ℝ) + s / 2)) : ℝ) : ℂ) •
    radialForm n

/-- For every linear function `L` of forms the integral of `L p_τ` over all times converges
absolutely, and it is `L ω` with `ω = normalForm n`. At `n = 0` the forms `p_τ` and `ω` are zero. -/
theorem integral_times (n : Space r s) (L : Grassmann (Dir r s) →ₗ[ℂ] ℂ) :
    IntegrableOn (fun τ => L (propagatorP (n, τ))) (Set.Ioi 0) ∧
      ∫ τ in Set.Ioi (0 : ℝ), L (propagatorP (n, τ)) = L (normalForm n) := by
  have h1 : Set.EqOn (fun τ : ℝ => ((π ^ (-(s : ℝ) / 2) * (τ ^ (-((r : ℝ) + s / 2) - 1) *
      Real.exp (-Space.esq n / τ)) : ℝ) : ℂ) * L (radialForm n))
      (fun τ => L (propagatorP (n, τ))) (Set.Ioi 0) := fun τ hτ => by
    simp only [propagatorP_radial n hτ, map_smul, smul_eq_mul]
    rw [show radialPower r s = -((r : ℝ) + s / 2) - 1 by unfold radialPower; ring]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [radialForm_zero, map_zero, mul_zero] at h1
    rw [← setIntegral_congr_fun measurableSet_Ioi h1, normalForm, radialForm_zero, smul_zero,
      map_zero, integral_zero]
    exact ⟨integrableOn_zero.congr_fun h1 measurableSet_Ioi, rfl⟩
  have ha : 0 < (r : ℝ) + s / 2 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · rcases s.eq_zero_or_pos with rfl | hs
      · exact absurd (Subsingleton.elim n 0) hn
      · positivity
    · positivity
  obtain ⟨h2, h3⟩ := integral_rpow_mul_exp_div ha (Space.esq_pos hn)
  refine ⟨IntegrableOn.congr_fun ((h2.const_mul _).ofReal.mul_const _) h1 measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const, integral_complex_ofReal,
    integral_const_mul, h3, normalForm, map_smul, smul_eq_mul, mul_assoc]

/-- **The propagator integrated over all times.** At `n = 0` both sides are zero. -/
theorem integral_normalForm (n : Space r s) (I : Finset (Dir r s)) :
    ∫ τ in Set.Ioi (0 : ℝ), Grassmann.coeff I (propagatorP (n, τ)) =
      Grassmann.coeff I (normalForm n) :=
  (integral_times n _).2

/-- **The propagator integrated over the defect and over all times** is the form `normalForm`, up to
a sign. At `n = 0` both sides are zero. -/
theorem integral_source (n : Space r s) (I : Finset (Dir (h+r) (t+s))) :
    ∫ τ in Set.Ioi (0 : ℝ), ((π ^ (-(h : ℝ)) : ℝ) : ℂ) * ∫ y : Space h t,
      Grassmann.coeff I (berezin (tangentList h t r s) (propagatorP (joinPoint y n, τ))) =
        (-1 : ℂ) ^ (h + t + r * t) *
          Grassmann.coeff I (ext (normalDir h t r s) (normalForm n)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun τ hτ => integral_defect (coeff I) n hτ,
    integral_const_mul]
  exact congrArg _ (integral_times n (coeff I ∘ₗ (ext (normalDir h t r s)).toLinearMap)).2

/-- The integral over the defect and over all times converges absolutely. -/
theorem integrable_source (n : Space r s) (I : Finset (Dir (h+r) (t+s))) :
    Integrable (fun p : Space h t × ℝ => Grassmann.coeff I
      (berezin (tangentList h t r s) (propagatorP (joinPoint p.1 n, p.2))))
        (volume.prod (volume.restrict (Set.Ioi 0))) := by
  let G (τ : ℝ) : ℂ := coeff I (ext (normalDir h t r s) (propagatorP (n, τ)))
  have h1 : IntegrableOn G (Set.Ioi 0) :=
    (integral_times n (coeff I ∘ₗ (ext (normalDir h t r s)).toLinearMap)).1
  have h2 {τ : ℝ} (hτ : 0 < τ) : Integrable (heatRho (H := h) (T := t) τ) :=
    not_imp_comm.mp integral_undef (by rw [integral_heatRho hτ]; positivity)
  have h3 : Measurable fun p : Space h t × ℝ => heatDensity p.2 p.1 := by
    simp only [heatDensity_eq, propagatorWeight, sCoord, yCoord]
    fun_prop
  have h4 : AEStronglyMeasurable (fun p : Space h t × ℝ => heatDensity p.2 p.1 * G p.2)
      (volume.prod (volume.restrict (Set.Ioi 0))) :=
    h3.aestronglyMeasurable.mul h1.aestronglyMeasurable.comp_snd
  have h5 := (integrable_prod_iff' h4).mpr ⟨(ae_restrict_iff' measurableSet_Ioi).mpr
    (.of_forall fun τ hτ => by
      simp only [heatDensity_eq_ofReal hτ]
      exact (h2 hτ).ofReal.mul_const _),
    (h1.norm.const_mul (π ^ h)).congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun τ hτ => by
        simp only [norm_mul, integral_mul_const, heatDensity_eq_ofReal hτ, norm_real,
          Real.norm_of_nonneg (heatRho_nonneg τ hτ _), integral_heatRho hτ]))⟩
  refine (h5.const_mul ((-1 : ℂ) ^ (h + t + r * t))).congr (.of_forall fun p => ?_)
  simp only [G, berezin_propagatorP, map_smul, smul_eq_mul, mul_assoc]

/-- The propagator of the bulk, integrated over all times first and then over the defect. -/
theorem integral_normalForm_joinPoint (n : Space r s) (I : Finset (Dir (h+r) (t+s))) :
    ((π ^ (-(h : ℝ)) : ℝ) : ℂ) * ∫ y : Space h t,
      Grassmann.coeff I (berezin (tangentList h t r s) (normalForm (joinPoint y n))) =
        (-1 : ℂ) ^ (h + t + r * t) *
          Grassmann.coeff I (ext (normalDir h t r s) (normalForm n)) := by
  rw [← integral_source, integral_const_mul, ← integral_integral_swap (integrable_source n I)]
  refine congrArg _ (integral_congr_ae (.of_forall fun y => ?_))
  exact (integral_times (joinPoint y n) (coeff I ∘ₗ berezin (tangentList h t r s))).2.symm

/-! ### Low codimension -/

/-- **One real direction.** The form is `-½ sign u`: it jumps at the wall `u = 0`. -/
theorem normalForm_wall (u : ℝ) : normalForm ((fun _ => 0, fun _ => u) : Space 0 1) =
    ((-((SignType.sign u : ℤ) : ℝ) / 2 : ℝ) : ℂ) • 1 := by
  have h1 : radialForm ((fun _ => 0, fun _ => u) : Space 0 1) = ((-u / 2 : ℝ) : ℂ) • 1 := by
    change timeCoeff (θ ∘ radialGen) (radialLinear _) [.inr 0] = _
    simp [timeCoeff, radialLinear]
  have h2 : Space.esq ((fun _ => 0, fun _ => u) : Space 0 1) = u ^ 2 := by simp [Space.esq]
  have h3 : |u|⁻¹ * u = SignType.sign u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · nth_rw 2 [← sign_mul_abs u]
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hu), mul_one]
  rw [normalForm, h1, h2, smul_smul, ← ofReal_mul, Nat.cast_zero, Nat.cast_one, zero_add,
    rpow_mul_Gamma_half, one_mul, Real.rpow_neg (sq_nonneg u), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, mul_div_assoc', mul_neg, h3, SignType.intCast_cast]

/-- **One complex direction.** The form is `-1/z`. -/
theorem normalForm_pole (z : ℂ) : normalForm ((fun _ => z, fun _ => 0) : Space 1 0) =
    (-z⁻¹) • 1 := by
  have h1 : radialForm ((fun _ => z, fun _ => 0) : Space 1 0) = (-(starRingEnd ℂ) z) • 1 := by
    change timeCoeff (θ ∘ radialGen) (radialLinear _) [.inl 0] = _
    simp [timeCoeff, radialLinear]
  have h2 : Space.esq ((fun _ => z, fun _ => 0) : Space 1 0) = ‖z‖ ^ 2 := by simp [Space.esq]
  rw [normalForm, h1, h2, smul_smul, Complex.inv_def, Complex.normSq_eq_norm_sq]
  congr 1
  simp [Real.rpow_neg_one, mul_comm]

/-- **One complex and one real direction.** The form is
`(½ u dz̄ - z̄ du) / (2 (|z|² + u²)^(3/2))`. -/
theorem normalForm_monopole (z : ℂ) (u : ℝ) :
    normalForm ((fun _ => z, fun _ => u) : Space 1 1) =
      (((2 * (‖z‖ ^ 2 + u ^ 2) ^ ((3 : ℝ) / 2))⁻¹ : ℝ) : ℂ) •
        (((u / 2 : ℝ) : ℂ) • θ (Dir.bar 0) - (starRingEnd ℂ) z • θ (Dir.real 0)) := by
  have h1 : radialForm ((fun _ => z, fun _ => u) : Space 1 1) =
      ((u / 2 : ℝ) : ℂ) • θ (Dir.bar 0) - (starRingEnd ℂ) z • θ (Dir.real 0) := by
    change timeCoeff (θ ∘ radialGen) (radialLinear _) [.inl 0, .inr 0] = _
    simp only [timeCoeff, radialLinear, radialGen, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Function.comp_apply, mul_zero, sub_zero, mul_smul_comm, ofReal_div,
      ofReal_ofNat]
    module
  have h2 : Space.esq ((fun _ => z, fun _ => u) : Space 1 1) = ‖z‖ ^ 2 + u ^ 2 := by
    simp [Space.esq]
  rw [normalForm, h1, h2]
  congr 2
  rw [Nat.cast_one, add_comm (1 : ℝ), Real.Gamma_add_one (by norm_num), mul_left_comm,
    rpow_mul_Gamma_half, mul_one, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
    Real.rpow_neg (by positivity), mul_inv, one_div]

end HTProof
end

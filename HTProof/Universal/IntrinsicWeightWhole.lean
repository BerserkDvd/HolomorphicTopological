module

public import HTProof.Universal.IntrinsicWeightOrder

/-!
# The contribution of the whole graph

Layer U, for D8 in section 7 of `SPEC.md`. Let `Γ` be a connected graph with bulk and defect
vertices. This file defines its integral `I_Γ` in the order of `SPEC.md` and states the limit of the
boundary terms of the whole graph with it.

* `relativeOmega` is the form `ω_Γ(λ, z)` of section 3.2 of `SPEC.md` with derivatives in the shifts
  `z`, at `z = 0`: the plane wave `exp(∑ λ_v · x_v)` times the propagators of the edges, in their
  order, integrated over the positions modulo translations along the defect. The last vertex has
  position zero along the defect, and the differentials of this position are left out.
* `relativeWeight` is the integral `I_Γ(λ)` over the times modulo scaling, with the orientation of
  statement U6: `∏ dt_e` contracted with `∑ t_e ∂/∂t_e` in the first slot. It converges absolutely
  (`relative_integrable`).
* `relativePoly` is the polynomial in the momenta with these values (`eval_relativePoly`,
  `relativePoly_unique`).
* `whole_graph`: **the whole graph contributes `σ(Γ)` times the integral over the defect of `I_Γ(∂)`
  applied to the test form.** The sign `σ(Γ)` is `wholeSign`. The factor `vertexFactor h = π^(-h)`
  turns the Lebesgue measure in `action` into the volume of the defect in section 1 of `SPEC.md`.

If the graph is not tight, both sides vanish. The operator `integralPoly` of `IntrinsicWeight.lean`
is `π^(-h) σ(Γ) I_Γ` (`integralPoly_eq`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory MvPolynomial
open scoped Classical

section Form

variable {n m k h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) m)

theorem waveCoeff_relative (K : Finset (Fin m)) (z : JointSpace n Dᶜ.card h t r s) (τ : Times m) :
    waveCoeff D G h t r s K z τ = wholeSign D h t r s * coeff (relativeOutput D h t r s K)
      (product D G (G.edgeSet D) h t r s 0 (ambient D ((anchorPos n h t z.1, z.2), τ))) := by
  rw [waveCoeff, leftTest_last, coeff_last]

/-- **The form `ω_Γ` of section 3.2 of `SPEC.md`** for a graph with bulk and defect vertices, with
derivatives in the shifts given by the word `u`. The positions are taken modulo translations along
the defect: the last vertex has position zero along the defect, and the differentials of this
position are left out. The plane wave `exp(∑ λ_v · x_v)` times the propagators of the edges, in
their order, is integrated over the other positions, in their order. The power of `π` normalizes the
volumes. -/
def relativeOmega (u : Fin k → Fin m × Fin (h+r)) (lam : Fin (n+1) → Fin (h+r) → ℂ) (t s : ℕ) :
    TimeForm m := fun τ => ∑ K, (((Real.pi ^ (-((h * n + r * Dᶜ.card : ℕ) : ℝ)) : ℝ) : ℂ) *
  ∫ z : JointSpace n Dᶜ.card h t r s,
    planeWave lam (ambient D ((anchorPos n h t z.1, z.2), τ)) *
      G.lift.zFactor u (ambient D ((anchorPos n h t z.1, z.2), τ)) *
      coeff (relativeOutput D h t r s K)
        (product D G (G.edgeSet D) h t r s 0 (ambient D ((anchorPos n h t z.1, z.2), τ)))) •
  monomial K

/-- The momenta along the defect of the vertices except the last one. -/
def tangentMomenta (lam : Fin (n+1) → Fin (h+r) → ℂ) : Fin n → Fin h → ℂ :=
  fun v a => lam v.castSucc (Fin.castAdd r a)

/-- The normal momenta of the bulk vertices. -/
def normalMomenta (lam : Fin (n+1) → Fin (h+r) → ℂ) : Fin Dᶜ.card → Fin r → ℂ :=
  fun v a => lam (outerVertex D v) (Fin.natAdd h a)

theorem planeWave_point (lam : Fin (n+1) → Fin (h+r) → ℂ) (z : JointSpace n Dᶜ.card h t r s)
    (τ : Times m) : planeWave lam (ambient D ((anchorPos n h t z.1, z.2), τ)) =
      planeWave (tangentMomenta lam) ((z.1, τ) : GraphSpace n m h t) *
        planeWave (normalMomenta D lam) ((z.2, τ) : GraphSpace Dᶜ.card m r s) := by
  rw [wave_factors D lam (on_ambient D _), tangent_ambient, normal_ambient]
  congr 1
  simp only [planeWave, Fin.sum_univ_castSucc, anchorPos_castSucc, anchorPos_last]
  simp [tangentMomenta]

theorem coeff_relativeOmega (u : Fin k → Fin m × Fin (h+r)) (lam : Fin (n+1) → Fin (h+r) → ℂ)
    (K : Finset (Fin m)) (τ : Times m) : coeff K (relativeOmega D G u lam t s τ) =
      ((Real.pi ^ (-((h * n + r * Dᶜ.card : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∫ z : JointSpace n Dᶜ.card h t r s,
          planeWave lam (ambient D ((anchorPos n h t z.1, z.2), τ)) *
            G.lift.zFactor u (ambient D ((anchorPos n h t z.1, z.2), τ)) *
            coeff (relativeOutput D h t r s K) (product D G (G.edgeSet D) h t r s 0
              (ambient D ((anchorPos n h t z.1, z.2), τ))) := by
  have hc (I : Finset (Fin m)) : coeff K (monomial I) = if I = K then 1 else 0 := by
    simp [coeff, Finsupp.single_apply]
  simp only [relativeOmega, map_sum, map_smul, hc, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem normalization_last : normalization D h r = vertexFactor h *
    ((Real.pi ^ (-((h * n + r * Dᶜ.card : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [normalization, vertexFactor, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
  push_cast
  congr 2
  ring

end Form

variable {n m k h t r s : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) (m+1))

/-- **The integral `I_Γ` of statement U6** for a graph with bulk and defect vertices: the form
`ω_Γ` integrated over the times modulo scaling. The space of times is covered by the faces on which
one of the times is the largest and equal to one, and `∏ dt_e` is contracted with `∑ t_e ∂/∂t_e` in
the first slot. This is the orientation of `Graph.I`, the integral for a theory without a
defect. -/
def relativeWeight (u : Fin k → Fin (m+1) × Fin (h+r)) (lam : Fin (n+1) → Fin (h+r) → ℂ)
    (t s : ℕ) : ℂ :=
  ∑ e, ∫ x in timeCube m,
    coeff Finset.univ (θ e * relativeOmega D G u lam t s (faceTimes e x))

/-- With a derivative in a normal shift of an edge of the defect the integrand vanishes. -/
theorem relativeOmega_improper {u : Fin k → Fin (m+1) × Fin (h+r)}
    (hx : ¬ ProperShifts D G (List.ofFn u)) (lam : Fin (n+1) → Fin (h+r) → ℂ) (τ : Times (m+1)) :
    relativeOmega D G u lam t s τ = 0 := by
  have hw (z : Points D h t r s (m+1)) : G.lift.zFactor u (ambient D z) = 0 :=
    (zFactor_ofFn _ u _).symm.trans (zFactor_improper hx z)
  refine Finset.sum_eq_zero fun K _ => ?_
  simp only [hw, mul_zero, zero_mul, integral_zero, zero_smul]

variable (hg : G.Connected) (hd : D.Nonempty)

section Compare

include hg hd

/-- The form `ω_Γ` and the wedge of the two plane-wave integrals. -/
theorem relativeOmega_eq {u : Fin k → Fin (m+1) × Fin (h+r)}
    (hx : ProperShifts D G (List.ofFn u)) (lam : Fin (n+1) → Fin (h+r) → ℂ)
    (K : Finset (Fin (m+1))) {τ : Times (m+1)} (hτ : ∀ e, 0 < τ e) :
    vertexFactor h * wholeSign D h t r s * coeff K (relativeOmega D G u lam t s τ) =
      weightConst D G h t r s * coeff K (omega G (G.contract D) (clocks D G) (tangentMomenta lam)
        (normalMomenta D lam) 0 0 (tangentShifts (List.ofFn u)).get
          (normalShifts D G (List.ofFn u)).get t s τ) := by
  rw [← omega_wave D G hg hd _ _ _ _ K hτ, coeff_relativeOmega, normalization_last]
  have he (z : JointSpace n Dᶜ.card h t r s) : waveDensity D G h t r s (tangentMomenta lam)
      (normalMomenta D lam) (tangentShifts (List.ofFn u)).get (normalShifts D G (List.ofFn u)).get
        K z τ =
      wholeSign D h t r s * (planeWave lam (ambient D ((anchorPos n h t z.1, z.2), τ)) *
        G.lift.zFactor u (ambient D ((anchorPos n h t z.1, z.2), τ)) *
        coeff (relativeOutput D h t r s K)
          (product D G (G.edgeSet D) h t r s 0 (ambient D ((anchorPos n h t z.1, z.2), τ)))) := by
    rw [← zFactor_ofFn G.lift u, zFactor_shifts hx, planeWave_point, waveDensity,
      waveCoeff_relative, zFactor_last]
    change _ * planeWave (normalMomenta D lam)
      ((z.2, τ) : GraphSpace Dᶜ.card (m+1) r s) * _ * _ = _
    ring
  simp only [he, integral_const_mul]
  ring

theorem relativeDensity_eq {u : Fin k → Fin (m+1) × Fin (h+r)}
    (hx : ProperShifts D G (List.ofFn u)) (lam : Fin (n+1) → Fin (h+r) → ℂ) (e : Fin (m+1))
    {x : Times m} (hy : x ∈ timeCube m) : vertexFactor h * wholeSign D h t r s *
        coeff Finset.univ (θ e * relativeOmega D G u lam t s (faceTimes e x)) =
      weightConst D G h t r s * faceDensity G (G.contract D) (clocks D G) (tangentMomenta lam)
        (normalMomenta D lam) 0 0 (tangentShifts (List.ofFn u)).get
          (normalShifts D G (List.ofFn u)).get t s e x := by
  rw [coeff_univ_θ_mul_eq, faceDensity_coeff, mul_left_comm,
    relativeOmega_eq D G hg hd hx lam _ (faceTimes_pos e hy)]
  ring

end Compare

theorem wholeFactor_ne : vertexFactor h * wholeSign D h t r s ≠ 0 :=
  mul_ne_zero (vertexFactor_ne h) (left_ne_zero_of_mul_eq_one (wholeSign_sq (D := D)))

variable (hu : Dᶜ.Nonempty) (u : Fin k → Fin (m+1) × Fin (h+r))
include hg hd hu

/-- **The integral `I_Γ` converges absolutely** over the times. The integrand is an integral over
the positions, which converges absolutely for all positive times (`waveDensity_integrable`). -/
theorem relative_integrable (lam : Fin (n+1) → Fin (h+r) → ℂ) (e : Fin (m+1)) :
    IntegrableOn (fun x => coeff Finset.univ (θ e * relativeOmega D G u lam t s (faceTimes e x)))
      (timeCube m) volume := by
  by_cases hx : ProperShifts D G (List.ofFn u)
  swap
  · simp only [relativeOmega_improper D G hx, mul_zero, map_zero]
    exact integrableOn_zero
  have hi : IntegrableOn (fun x => (vertexFactor h * wholeSign D h t r s)⁻¹ *
      (weightConst D G h t r s * faceDensity G (G.contract D) (clocks D G) (tangentMomenta lam)
        (normalMomenta D lam) 0 0 (tangentShifts (List.ofFn u)).get
          (normalShifts D G (List.ofFn u)).get t s e x)) (timeCube m) volume :=
    ((weight_integrable D G hg hd _ _ _ _ hu e).const_mul _).const_mul _
  refine hi.congr_fun (fun x hy => ?_) measurableSet_timeCube
  dsimp only
  rw [← relativeDensity_eq D G hg hd hx lam e hy, inv_mul_cancel_left₀ (wholeFactor_ne D)]

omit hg hd hu

/-- **The integral `I_Γ` as a polynomial in the momenta** of the vertices. The word `u` lists the
derivatives in the shifts of the edges. -/
def relativePoly {m : ℕ} (D : Finset (Fin (n+1))) (G : Graph (n+1) m)
    (u : Fin k → Fin m × Fin (h+r)) (t s : ℕ) : Momenta (n+1) h r :=
  (vertexFactor h * wholeSign D h t r s)⁻¹ • integralPoly D G (G.edgeSet D) u t s

theorem integralPoly_eq {m : ℕ} {D : Finset (Fin (n+1))} {G : Graph (n+1) m} {E : Finset (Fin m)}
    (hl : Laman D G E h t r s) (u : Fin k → Fin m × Fin (h+r)) : integralPoly D G E u t s =
      (vertexFactor h * wholeSign D h t r s) • relativePoly D G u t s := by
  obtain rfl := hl.2.1
  rw [relativePoly, smul_smul, mul_inv_cancel₀ (wholeFactor_ne D), one_smul]

include hg hd hu

/-- **The contribution of the whole graph**, section 7 of `SPEC.md`: the limit of its boundary terms
at small scales is `σ(Γ)` times the integral over the defect of `I_Γ(∂)` applied to the test
form. -/
theorem whole_graph (hc : 0 < r+s) (a : Probe (n+1) h t r s) :
    localValue D G (G.edgeSet D) u a = wholeSign D h t r s *
      (vertexFactor h * action a (relativePoly D G u t s)) := by
  rw [local_integral hg hd hu (Finset.Subset.refl _) hc u a, relativePoly, map_smul, smul_eq_mul,
    ← mul_assoc, mul_comm (wholeSign D h t r s), mul_inv_cancel_left₀ (wholeFactor_ne D)]

end HTProof.Graph.Defect.Intrinsic
end

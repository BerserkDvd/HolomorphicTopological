module

public import HTProof.Universal.GraphFace
public import HTProof.Universal.GraphLaman
public import HTProof.Universal.GraphAnchor
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Statement U6: the integral of `ω_Γ` over the projectivized Schwinger times converges

Layer U of `SPEC.md`, section 3.3. No field appears here.

Everything is stated for `∂_z^q ω_Γ(λ, z)` (`Graph.omegaD`), with `q` a word in the shifts. At
`z = 0` these are the coefficients of the formal series in the shifts, which is the statement
of `SPEC.md`; for the empty word it is the form `ω_Γ(λ, z)` at complex shifts
(`Graph.faceDensity_nil`).

The projectivization `ℙ_Γ` of the positive Schwinger times is represented by the part of the
boundary of the unit cube where the largest time is `1`: the union over the edges `e₀` of the
faces `t_(e₀) = 1`, `0 < t_e ≤ 1` for the other edges (`faceTimes`, `timeCube`). On the face of
`e₀` the form restricts to its density `Graph.faceDensity`: the coefficient of `dt_0 ⋯ dt_m` in
`dt_(e₀) ∂_z^q ω_Γ`. This is the orientation of the boundary of the cube with the outward
normal first: `Graph.faceDensity_eq` gives the sign `(-1)^(e₀)` explicitly.

* `Graph.norm_faceDensity_le`: for a connected Laman graph the density on each face is at most
  a constant times `∏ t_e ^ (-1 + 1 / (2 (m + 1)))`, the product over the other edges.
* `Graph.u6`: so the density is absolutely integrable on each face.
* `Graph.I`: the integral `∂_z^q I_Γ(λ; z)`, the sum over the faces.
* `Graph.I_permVertices`: a permutation `π` of the vertices multiplies it by `sign(π)^(H+T)`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The cube `(0, 1]^m` of the times of the edges other than a given one. -/
def timeCube (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) 1

theorem measurableSet_timeCube : MeasurableSet (timeCube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The Schwinger times on the face of the edge `e₀`: its time is `1`, the others are given. -/
def faceTimes (e₀ : Fin (m + 1)) (t' : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) e₀ 1 t'

theorem faceTimes_same (e₀ : Fin (m + 1)) (t' : Fin m → ℝ) : faceTimes e₀ t' e₀ = 1 := by
  rw [faceTimes, Fin.insertNth_apply_same]

theorem faceTimes_succAbove (e₀ : Fin (m + 1)) (t' : Fin m → ℝ) (j : Fin m) :
    faceTimes e₀ t' (e₀.succAbove j) = t' j := by
  rw [faceTimes, Fin.insertNth_apply_succAbove]

theorem continuous_faceTimes (e₀ : Fin (m + 1)) :
    Continuous fun t' : Fin m → ℝ => faceTimes e₀ t' :=
  Continuous.finInsertNth (A := fun _ => ℝ) e₀ continuous_const continuous_id

theorem faceTimes_pos (e₀ : Fin (m + 1)) {t' : Fin m → ℝ} (ht' : t' ∈ timeCube m) :
    ∀ e, 0 < faceTimes e₀ t' e := by
  rw [Fin.forall_iff_succAbove e₀]
  refine ⟨by rw [faceTimes_same]; exact one_pos, fun j => ?_⟩
  rw [faceTimes_succAbove]
  exact (ht' j (Set.mem_univ j)).1

/-- The density of `∂_z^q ω_Γ(λ, z)` on the face of the edge `e₀`: the coefficient of
`dt_0 ⋯ dt_m` in `dt_(e₀) ∂_z^q ω_Γ`, at the times of the face. -/
noncomputable def Graph.faceDensity (G : Graph (n + 1) (m + 1)) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (e₀ : Fin (m + 1)) (t' : Fin m → ℝ) : ℂ :=
  Grassmann.coeff Finset.univ (Grassmann.θ e₀ * G.omegaD T lam z q (faceTimes e₀ t'))

/-- For the empty word, the density is that of `ω_Γ(λ, z)`. -/
theorem Graph.faceDensity_nil (G : Graph (n + 1) (m + 1)) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin 0 → Fin (m + 1) × Fin H) (e₀ : Fin (m + 1))
    (t' : Fin m → ℝ) :
    G.faceDensity T lam z q e₀ t'
      = Grassmann.coeff Finset.univ (Grassmann.θ e₀ * G.omega T lam z (faceTimes e₀ t')) := by
  rw [Graph.faceDensity, G.omegaD_nil]

/-- **The orientation, explicitly.** The density on the face of the edge `e₀` is `(-1)^(e₀)`
times the coefficient of `∏_(e ≠ e₀) dt_e`, the differentials in the order of the edges. This
is the flux through the upper face `t_(e₀) = 1` in the divergence theorem for a box whose
coordinates are the Schwinger times in the order of the edges, the box of `SPEC.md`, section
3.2. Equivalently, the boundary is oriented with the outward normal first, and `ℙ_Γ` by the
contraction of `dt_0 ⋯ dt_m` with the Euler vector field in the first slot. -/
theorem Graph.faceDensity_eq (G : Graph (n + 1) (m + 1)) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) (e₀ : Fin (m + 1))
    (t' : Fin m → ℝ) :
    G.faceDensity T lam z q e₀ t'
      = (-1 : ℂ) ^ e₀.val
        * Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q (faceTimes e₀ t')) := by
  rw [Graph.faceDensity, Grassmann.coeff_univ_θ_mul_eq]

/-- A product of powers with exponent above `-1` is integrable on the cube. -/
theorem integrableOn_prod_rpow (m : ℕ) {ρ : ℝ} (hρ : -1 < ρ) :
    IntegrableOn (fun t' : Fin m → ℝ => ∏ j, t' j ^ ρ) (timeCube m) volume := by
  have h1 : Integrable (fun x : ℝ => x ^ ρ) ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hρ)
  have h := Integrable.fintype_prod (ι := Fin m) (f := fun _ (x : ℝ) => x ^ ρ)
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 1)) (fun _ => h1)
  rw [← Measure.restrict_pi_pi] at h
  rw [IntegrableOn, timeCube, volume_pi]
  exact h

/-- **The bound of the density on the faces.** For a connected Laman graph there is a constant
`C` such that on every face the density is at most `C ∏ t_e ^ (-1 + 1 / (2 (m + 1)))`. -/
theorem Graph.norm_faceDensity_le (G : Graph (n + 1) (m + 1)) (hG : G.Connected)
    (hL : G.Laman H T) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e₀ : Fin (m + 1)) (t' : Fin m → ℝ), t' ∈ timeCube m →
      ‖G.faceDensity T lam z q e₀ t'‖ ≤ C * ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := G.face_bound (T := T) hG (fun σ N hN1 hNm =>
    G.rank_permEdges_of_tau_nonneg hL.2 σ N hN1 (hNm.trans (Nat.le_succ m))) lam z q
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Fin (m + 1) → ℝ, c₂ = fun e => ‖Grassmann.coeff Finset.univ
      (Grassmann.θ e * Grassmann.monomial (Finset.univ.erase e))‖ := ⟨_, rfl⟩
  have hc₂0 : ∀ e, 0 ≤ c₂ e := fun e => by
    rw [hc₂]
    exact norm_nonneg _
  refine ⟨(∑ e, c₂ e) * C, mul_nonneg (Finset.sum_nonneg fun e _ => hc₂0 e) hC0, ?_⟩
  intro e₀ t' ht'
  have ht'pos : ∀ j, 0 < t' j := fun j => (ht' j (Set.mem_univ j)).1
  have ht'le : ∀ j, t' j ≤ 1 := fun j => (ht' j (Set.mem_univ j)).2
  obtain ⟨t, htdef⟩ : ∃ t : Fin (m + 1) → ℝ, t = faceTimes e₀ t' := ⟨_, rfl⟩
  have ht0 : t e₀ = 1 := by rw [htdef, faceTimes_same]
  have hts : ∀ j, t (e₀.succAbove j) = t' j := fun j => by rw [htdef, faceTimes_succAbove]
  have htpos : ∀ e, 0 < t e := by
    rw [htdef]
    exact faceTimes_pos e₀ ht'
  have htmax : ∀ e, t e ≤ t e₀ := by
    rw [Fin.forall_iff_succAbove e₀]
    refine ⟨le_rfl, fun j => ?_⟩
    rw [hts, ht0]
    exact ht'le j
  have hprod : ∏ e ∈ Finset.univ.erase e₀, t e = ∏ j, t' j := by
    have h1 := Finset.mul_prod_erase Finset.univ t (Finset.mem_univ e₀)
    rw [Fin.prod_univ_succAbove t e₀, ht0, one_mul, one_mul] at h1
    rw [h1]
    exact Finset.prod_congr rfl fun j _ => hts j
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = ‖Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q t)‖ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact norm_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ j, t' j := ⟨_, rfl⟩
  have hPpos : 0 < P := by
    rw [hP]
    exact Finset.prod_pos fun j _ => ht'pos j
  have hQ1 : A * P ≤ C := by
    have h := hC e₀ t htpos htmax ht0 e₀
    rw [hprod, ht0, Real.sqrt_one, mul_one, ← hA, ← hP] at h
    exact h
  have hQ2 : ∀ j, A * P ≤ C * Real.sqrt (t' j) := fun j => by
    have h := hC e₀ t htpos htmax ht0 (e₀.succAbove j)
    rw [hprod, hts, ← hA, ← hP] at h
    exact h
  have hQ0 : 0 ≤ A * P := mul_nonneg hA0 hPpos.le
  -- the product of the `m + 1` bounds
  have hpow : (A * P) ^ (m + 1) ≤ C ^ (m + 1) * ∏ j, Real.sqrt (t' j) := by
    calc (A * P) ^ (m + 1) = (A * P) * ∏ _j : Fin m, (A * P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
      _ ≤ C * ∏ j : Fin m, (C * Real.sqrt (t' j)) :=
          mul_le_mul hQ1 (Finset.prod_le_prod₀ (fun _ _ => hQ0) fun j _ => hQ2 j)
            (Finset.prod_nonneg fun _ _ => hQ0) hC0
      _ = C ^ (m + 1) * ∏ j, Real.sqrt (t' j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  -- the root of order `m + 1`
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∏ j, t' j ^ (1 / (2 * ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hroot : A * P ≤ C * X := by
    have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have h1 := Real.rpow_le_rpow (pow_nonneg hQ0 _) hpow hm1
    rw [Real.pow_rpow_inv_natCast hQ0 (Nat.succ_ne_zero m),
      Real.mul_rpow (pow_nonneg hC0 _) (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _),
      Real.pow_rpow_inv_natCast hC0 (Nat.succ_ne_zero m),
      ← Real.finsetProd_rpow _ _ (fun j _ => Real.sqrt_nonneg _)] at h1
    have h2 : ∀ j, Real.sqrt (t' j) ^ ((m + 1 : ℕ) : ℝ)⁻¹
        = t' j ^ (1 / (2 * ((m : ℝ) + 1))) := fun j => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ht'pos j).le]
      congr 1
      push_cast
      field_simp
    simp only [h2] at h1
    rw [hX]
    exact h1
  have hY : ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) = P⁻¹ * X := by
    have h3 : ∀ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1)))
        = (t' j)⁻¹ * t' j ^ (1 / (2 * ((m : ℝ) + 1))) := fun j => by
      rw [Real.rpow_add (ht'pos j), Real.rpow_neg_one]
    simp only [h3]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← hP, ← hX]
  have hfinal : A ≤ C * ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
    rw [hY]
    calc A = (A * P) / P := by field_simp
      _ ≤ (C * X) / P := div_le_div_of_nonneg_right hroot hPpos.le
      _ = C * (P⁻¹ * X) := by field_simp
  have hprod0 : 0 ≤ C * ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := hA0.trans hfinal
  have hsingle : c₂ e₀ ≤ ∑ e, c₂ e :=
    Finset.single_le_sum (f := c₂) (fun e _ => hc₂0 e) (Finset.mem_univ e₀)
  rw [Graph.faceDensity, ← htdef, Grassmann.coeff_univ_θ_mul, norm_mul, ← hA]
  have hc₂e : ‖Grassmann.coeff Finset.univ
      (Grassmann.θ e₀ * Grassmann.monomial (Finset.univ.erase e₀))‖ = c₂ e₀ := by
    rw [hc₂]
  rw [hc₂e, mul_assoc]
  exact mul_le_mul hsingle hfinal hA0 (Finset.sum_nonneg fun e _ => hc₂0 e)

/-- **Statement U6 of `SPEC.md`: absolute convergence.** For a connected Laman graph and a
word `q` in the shifts, the density of `∂_z^q ω_Γ(λ, z)` is absolutely integrable on each face
of the cube of Schwinger times where the largest time is `1`. At `z = 0` this is the
convergence of the coefficient of each monomial in the shifts. -/
theorem Graph.u6 (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (hL : G.Laman H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H)
    (e₀ : Fin (m + 1)) :
    IntegrableOn (G.faceDensity T lam z q e₀) (timeCube m) volume := by
  obtain ⟨C, hC0, hC⟩ := G.norm_faceDensity_le (T := T) hG hL lam z q
  have hρ : (-1 : ℝ) < -1 + 1 / (2 * ((m : ℝ) + 1)) := by
    have h : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  have hg : Integrable (fun t' : Fin m → ℝ =>
      C * ∏ j, t' j ^ (-1 + 1 / (2 * ((m : ℝ) + 1)))) (volume.restrict (timeCube m)) :=
    (integrableOn_prod_rpow m hρ).const_mul C
  have hcont : ContinuousOn (G.faceDensity T lam z q e₀) (timeCube m) := by
    intro t' ht'
    refine ContinuousAt.continuousWithinAt ?_
    have hd := G.continuousAt_coeff_omegaD hG T lam z q (Finset.univ.erase e₀)
      (faceTimes_pos e₀ ht')
    have hfun : G.faceDensity T lam z q e₀ = fun s =>
        Grassmann.coeff Finset.univ
            (Grassmann.θ e₀ * Grassmann.monomial (Finset.univ.erase e₀))
          * (fun t => Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q t))
              (faceTimes e₀ s) := by
      funext s
      rw [Graph.faceDensity, Grassmann.coeff_univ_θ_mul]
    rw [hfun]
    exact continuousAt_const.mul (ContinuousAt.comp
      (g := fun t => Grassmann.coeff (Finset.univ.erase e₀) (G.omegaD T lam z q t))
      hd (continuous_faceTimes e₀).continuousAt)
  refine Integrable.mono' hg (hcont.aestronglyMeasurable measurableSet_timeCube) ?_
  exact (ae_restrict_iff' measurableSet_timeCube).mpr
    (Filter.Eventually.of_forall fun t' ht' => hC e₀ t' ht')

/-- **The integral of `SPEC.md`, statement U6**: `∂_z^q I_Γ(λ; z)`, the integral of
`∂_z^q ω_Γ(λ, z)` over the part of the boundary of the cube of Schwinger times where the
largest time is `1`, the sum over the faces of the integrals of the densities. For the empty
word it is `I_Γ(λ; z)` at complex shifts; at `z = 0` it is `∏ n_(e,a)!` times the coefficient
of the monomial `∏_i z_(q i)` of the formal series `I_Γ(λ; z)`. -/
noncomputable def Graph.I (G : Graph (n + 1) (m + 1)) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) : ℂ :=
  ∑ e₀ : Fin (m + 1), ∫ t' in timeCube m, G.faceDensity T lam z q e₀ t'

/-- **Statement U6 of `SPEC.md`: permutation of the vertices.** A permutation `π` of the
vertices multiplies `∂_z^q I_Γ(λ; z)` by `sign(π)^(H+T)`. -/
theorem Graph.I_permVertices (G : Graph (n + 1) (m + 1)) (T : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    (G.permVertices π).I T (permLam π lam) z q
      = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) * G.I T lam z q := by
  rw [Graph.I, Graph.I, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_timeCube fun t' ht' => ?_
  simp only [Graph.faceDensity]
  rw [Graph.omegaD_permVertices_all T z q (faceTimes_pos e₀ ht') π G lam, mul_smul_comm,
    map_smul, smul_eq_mul]

end HTProof

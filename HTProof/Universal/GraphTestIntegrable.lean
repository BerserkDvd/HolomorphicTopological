module

public import HTProof.Universal.GraphTestCont
public import HTProof.Universal.GraphTestScale
public import HTProof.Universal.GraphConverge
public import HTProof.Universal.GraphBox
public import HTProof.Analysis.BoxLimit
public import HTProof.Analysis.ProductPowers

/-!
# The integral of test data is integrable on the cubes of Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

The graph has its last vertex at the origin, `τ(Γ[S]) ≥ 0` for every set `S` of at least two
vertices, and the test form has an envelope along auxiliary edges which, with the graph, are
connected.

* `Graph.norm_coeff_univ_wA_le`: the coefficient of all the `dt` is at most
  `C ∏ t_e ^ (-1 + 1 / (2 (m + 1)))` on the cube `(0, Λ]^(m+1)`.
* `Graph.integrableOn_coeff_univ_wA`: it is integrable on the cube.
* `Graph.tendsto_WA`: the integral over the box `[ε, L]^(m+1)` tends, as `ε → 0`, to the
  integral over `(0, L]^(m+1)`, for every `L > 0`.
* `Graph.norm_integral_coeff_univ_wA_le`: the integral over `(0, L]^(m+1)` is at most
  `C √L` for `L ≤ Λ`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m mA H T k : ℕ}

section Test

variable (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
  {τ : Fin mA → ℝ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- **The bound of the coefficient of all the `dt` on the cube `(0, Λ]^(m+1)`.** -/
theorem Graph.norm_coeff_univ_wA_le (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) Λ,
      ‖Grassmann.coeff Finset.univ (G.wA a q t)‖
        ≤ C * ∏ e, t e ^ (-1 + 1 / (2 * ((m : ℝ) + 1))) := by
  obtain ⟨C, hC0, hC⟩ := G.cube_bound_wA_le A hGA hτ ha hL q hΛ
  refine ⟨C, hC0, fun t ht => ?_⟩
  have htpos : ∀ e, 0 < t e := fun e => (ht e (Set.mem_univ e)).1
  have htle : ∀ e, t e ≤ Λ := fun e => (ht e (Set.mem_univ e)).2
  exact le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) hC0 t htpos
    fun e => hC t htpos htle e

/-- **The coefficient of all the `dt` is integrable on the cube `(0, Λ]^(m+1)` of Schwinger
times.** -/
theorem Graph.integrableOn_coeff_univ_wA (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) {Λ : ℝ} (hΛ : 0 < Λ) :
    IntegrableOn (fun t => Grassmann.coeff Finset.univ (G.wA a q t))
      (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) Λ) volume := by
  obtain ⟨C, hC0, hC⟩ := G.norm_coeff_univ_wA_le A hGA hτ ha hL q hΛ
  have hρ : (-1 : ℝ) < -1 + 1 / (2 * ((m : ℝ) + 1)) := by
    have h : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  have hmeas : MeasurableSet (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) Λ) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hg : Integrable (fun t : Fin (m + 1) → ℝ =>
      C * ∏ e, t e ^ (-1 + 1 / (2 * ((m : ℝ) + 1))))
      (volume.restrict (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) Λ)) :=
    (integrableOn_prod_rpow_Ioc (m + 1) hρ hΛ.le).const_mul C
  have hcont : ContinuousOn (fun t => Grassmann.coeff Finset.univ (G.wA a q t))
      (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) Λ) := fun t ht =>
    (G.continuousAt_coeff_wA A hGA hτ ha Finset.univ q
      fun e => (ht e (Set.mem_univ e)).1).continuousWithinAt
  refine Integrable.mono' hg (hcont.aestronglyMeasurable hmeas) ?_
  exact (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall fun t ht => hC t ht)

/-- The integral over the box `[ε, L]^(m+1)` of the coefficient of all the `dt` of the integral
of test data: the regulated amplitude, with the last vertex at the origin and a word of
insertions. -/
noncomputable def Graph.WA (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin (m + 1) × Fin H) (ε L : ℝ) : ℂ :=
  ∫ t in timeBox (m + 1) ε L, Grassmann.coeff Finset.univ (G.wA a q t)

/-- **The regulated amplitude has a limit as `ε → 0`**: the integral over `(0, L]^(m+1)`, for
every `L > 0`. -/
theorem Graph.tendsto_WA (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL0 : 0 < L) :
    Tendsto (fun ε : ℝ => G.WA a q ε L) (𝓝[>] 0)
      (𝓝 (∫ t in Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L,
        Grassmann.coeff Finset.univ (G.wA a q t))) := by
  exact tendsto_setIntegral_Icc_const (G.integrableOn_coeff_univ_wA A hGA hτ ha hL q hL0)

/-- **The amplitude at the scale `L` is of order `√L`.** For `0 < L ≤ Λ`, the integral over
`(0, L]^(m+1)` of the coefficient of all the `dt` is at most a constant times `√L`. -/
theorem Graph.norm_integral_coeff_univ_wA_le (hGA : (G.append A).Connected)
    (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ Λ →
      ‖∫ t in Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L,
          Grassmann.coeff Finset.univ (G.wA a q t)‖ ≤ C * Real.sqrt L := by
  obtain ⟨C, hC0, hC⟩ := G.norm_coeff_univ_wA_le A hGA hτ ha hL q hΛ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hρ : (-1 : ℝ) < -1 + δ := by linarith
  refine ⟨C * (1 / δ) ^ (m + 1), mul_nonneg hC0 (pow_nonneg (one_div_pos.mpr hδ0).le _),
    fun L hL0 hL1 => ?_⟩
  obtain ⟨cube, hcube⟩ : ∃ cube : Set (Fin (m + 1) → ℝ),
      cube = Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) L := ⟨_, rfl⟩
  have hmeas : MeasurableSet cube := by
    rw [hcube]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hsub : cube ⊆ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Ioc (0 : ℝ) Λ := by
    rw [hcube]
    intro t ht e he
    exact ⟨(ht e he).1, (ht e he).2.trans hL1⟩
  have hgint : IntegrableOn (fun t : Fin (m + 1) → ℝ => C * ∏ e, t e ^ (-1 + δ)) cube
      volume := by
    rw [hcube]
    exact (integrableOn_prod_rpow_Ioc (m + 1) hρ hL0.le).const_mul C
  have hbound : ∀ t ∈ cube, ‖Grassmann.coeff Finset.univ (G.wA a q t)‖
      ≤ C * ∏ e, t e ^ (-1 + δ) := fun t ht => by
    have h := hC t (hsub ht)
    rw [← hδ] at h
    exact h
  have h1 : ‖∫ t in cube, Grassmann.coeff Finset.univ (G.wA a q t)‖
      ≤ ∫ t in cube, C * ∏ e, t e ^ (-1 + δ) :=
    norm_integral_le_of_norm_le hgint
      ((ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall hbound))
  have h2 : ∫ t in cube, C * ∏ e, t e ^ (-1 + δ) = C * (L ^ δ / δ) ^ (m + 1) := by
    have e1 : -1 + δ + 1 = δ := by ring
    rw [integral_const_mul, hcube, integral_prod_rpow_Ioc (m + 1) hρ hL0.le, e1]
  have h3 : (L ^ δ / δ) ^ (m + 1) = (1 / δ) ^ (m + 1) * Real.sqrt L := by
    have h4 : (L ^ δ) ^ (m + 1) = Real.sqrt L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, Real.sqrt_eq_rpow]
      congr 1
      rw [hδ]
      push_cast
      field_simp
    rw [div_pow, h4, one_div, inv_pow]
    ring
  rw [← hcube]
  calc ‖∫ t in cube, Grassmann.coeff Finset.univ (G.wA a q t)‖
      ≤ ∫ t in cube, C * ∏ e, t e ^ (-1 + δ) := h1
    _ = C * (L ^ δ / δ) ^ (m + 1) := h2
    _ = C * (1 / δ) ^ (m + 1) * Real.sqrt L := by rw [h3]; ring

end Test

end HTProof

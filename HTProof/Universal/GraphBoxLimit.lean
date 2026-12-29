module

public import HTProof.Universal.GraphTestIntegrable
public import HTProof.Universal.GraphTestLift

/-!
# Statements U8(a) and U8(b): the limit `ε → 0` and the small scales

Layer U of `SPEC.md`, section 3.3. No field appears here.

`SPEC.md` reads `W^(ε,L)_Γ[a](z)` as a formal series in the shifts `z`. Its coefficients are
taken here along words `q` in the shifts (`Graph.wD`): for a word of length `k` the value is
`∂_z^q` of the series at `z = 0`. `d = H + T ≥ 1` is assumed.

* `Graph.WD`: the coefficient of the integral `W^(ε,L)_Γ[a](z)` along a word, the
  integral over the box `[ε, L]^(Γ₁)`. For the empty word it is `Graph.W` at zero shift.
* `Graph.WL`: the coefficient of `W^L_Γ[a](z)`, the integral over `(0, L]^(Γ₁)`.
* `Graph.tendsto_WD`: for a connected graph with at least one edge, test data `a` and `L > 0`,
  `Graph.WD` tends to `Graph.WL` as `ε → 0`.
* `Graph.u8a`: **statement U8(a)**: for a connected graph, the limit as `ε → 0` exists.
* `Graph.exists_norm_WL_le`: for `0 < L ≤ Λ` the amplitude at the scale `L` is at most a
  constant times `√L`.
* `Graph.u8b`: **statement U8(b)**: for a connected graph with at least one edge, the amplitude
  at the scale `L` tends to zero with `L`.

When `τ(Γ[S]) < 0` for some set `S` of at least two vertices the integrand vanishes (statement
U3) and both statements are trivial. Otherwise they come from the bounds for the graph with
one more vertex at the origin (`Graph.tendsto_WA`, `Graph.norm_integral_coeff_univ_wA_le`).

Statement U8(a) is known: it is Theorem 3.9 of Wang–Williams, arXiv:2407.08667v3, for `T = 0` a
theorem of Wang, arXiv:2401.08113, and for `(H,T) = (1,0)` Proposition B.1 of Li, arXiv:1112.4015.
For `H = 0`, `T ≥ 2` and trivalent graphs it is Proposition 15.2.5 of Costello, arXiv:0706.1533, who
follows Kontsevich. The proof here uses estimates on the box and no compactification of the
Schwinger times.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m H T k : ℕ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- The coefficient of the integral `W^(ε,L)_Γ[a](z)` of `SPEC.md`, section 3.2,
along the word `q` in the shifts. -/
noncomputable def Graph.WD (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) (ε L : ℝ) : ℂ :=
  ∫ t in timeBox m ε L, Grassmann.coeff Finset.univ (G.wD a q t)

/-- For the empty word the coefficient is the integral at zero shift. -/
theorem Graph.WD_nil (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin 0 → Fin m × Fin H) (ε L : ℝ) : G.WD a q ε L = G.W a 0 ε L := by
  rw [Graph.WD, Graph.W, G.wD_nil]

/-- The coefficient of the amplitude `W^L_Γ[a](z)` at the scale `L`, along the word `q` in the
shifts: the integral over `(0, L]^(Γ₁)`. By `Graph.tendsto_WD` it is the limit of `Graph.WD`
as `ε → 0`. -/
noncomputable def Graph.WL (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) (L : ℝ) : ℂ :=
  ∫ t in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L,
    Grassmann.coeff Finset.univ (G.wD a q t)

/-- Under the hypotheses of statement U3 the coefficients of `w_Γ[a]` vanish where all
Schwinger times are positive. -/
theorem Graph.wD_eq_zero (G : Graph n m) (hd : 0 < H + T) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (hτ : G.tau H T S < 0) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) : G.wD a q t = 0 := by
  have h0 : ∀ x : Fin n → Space H T,
      G.testForm a (0 : Fin m → Fin H → ℂ) (x, t) = 0 := fun x =>
    G.u3_testForm hd S hS hτ a 0 (p := (x, t)) ht
  simp only [Graph.wD, fibreIntegral, h0, smul_zero, map_zero]
  simp [Grassmann.integral]

section Edges

variable (G : Graph n (m + 1))

/-- **The regulated amplitude has a limit as `ε → 0`.** For a connected graph with at least
one edge, test data `a` and `L > 0`, each coefficient in the shifts of `W^(ε,L)_Γ[a]` tends to
the integral over `(0, L]^(Γ₁)`. -/
theorem Graph.tendsto_WD (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε : ℝ => G.WD a q ε L) (𝓝[>] 0) (𝓝 (G.WL a q L)) := by
  by_cases hτ : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · obtain ⟨v₀, henv⟩ := ha.exists_enveloped
    have h := G.lift.tendsto_WA (Graph.pin v₀) (hG.lift_append_pin v₀) (fun _ => one_pos) henv
      (G.tau_lift_nonneg hd hτ) q hL
    simp only [Graph.WA, ← G.wD_eq_wA a q] at h
    exact h
  · push Not at hτ
    obtain ⟨S, hS, hneg⟩ := hτ
    have hz : ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) →
        Grassmann.coeff Finset.univ (G.wD a q t) = 0 := fun t ht => by
      rw [G.wD_eq_zero hd S hS hneg a q ht, map_zero]
    have hWL : G.WL a q L = 0 := by
      rw [Graph.WL]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        hz t fun e => (ht e (Set.mem_univ e)).1
    have hWD : ∀ ε : ℝ, 0 < ε → G.WD a q ε L = 0 := fun ε hε => by
      rw [Graph.WD]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        hz t fun e => lt_of_lt_of_le hε (ht.1 e)
    rw [hWL]
    exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε => (hWD ε hε).symm)

/-- **The amplitude at the scale `L` is of order `√L`.** For a connected graph with at least
one edge, test data `a` and `Λ > 0`, there is a constant `C` with
`|W^L_Γ[a]| ≤ C √L` for `0 < L ≤ Λ`, coefficient by coefficient in the shifts. -/
theorem Graph.exists_norm_WL_le (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ Λ → ‖G.WL a q L‖ ≤ C * Real.sqrt L := by
  by_cases hτ : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · obtain ⟨v₀, henv⟩ := ha.exists_enveloped
    obtain ⟨C, hC0, hC⟩ := G.lift.norm_integral_coeff_univ_wA_le (Graph.pin v₀)
      (hG.lift_append_pin v₀) (fun _ => one_pos) henv (G.tau_lift_nonneg hd hτ) q hΛ
    refine ⟨C, hC0, fun L hL0 hLΛ => ?_⟩
    have h := hC L hL0 hLΛ
    simp only [← G.wD_eq_wA a q] at h
    exact h
  · push Not at hτ
    obtain ⟨S, hS, hneg⟩ := hτ
    refine ⟨0, le_rfl, fun L _ _ => ?_⟩
    have hWL : G.WL a q L = 0 := by
      rw [Graph.WL]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [G.wD_eq_zero hd S hS hneg a q fun e => (ht e (Set.mem_univ e)).1, map_zero]
    rw [hWL, norm_zero, zero_mul]

/-- **Statement U8(b) of `SPEC.md`: small scales.** For a connected graph with at least one
edge and test data `a`, the amplitude `W^L_Γ[a](z)` tends to zero with `L`, coefficient by
coefficient in the shifts. -/
theorem Graph.u8b (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) :
    Tendsto (fun L : ℝ => G.WL a q L) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := G.exists_norm_WL_le hG hd ha q one_pos
  have hsq : Tendsto (fun L : ℝ => C * Real.sqrt L) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => C * Real.sqrt L) (𝓝 0) (𝓝 (C * Real.sqrt 0)) :=
      (continuous_const.mul Real.continuous_sqrt).tendsto 0
    rw [Real.sqrt_zero, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with L hL
  exact hC L hL.1 hL.2

end Edges

/-- **Statement U8(a) of `SPEC.md`: finiteness.** For a connected graph, test data `a` and
`L > 0`, the integral `W^(ε,L)_Γ[a](z)` has a limit as `ε → 0`, coefficient by
coefficient in the shifts. For a graph with at least one edge the limit is `Graph.WL`
(`Graph.tendsto_WD`). -/
theorem Graph.u8a (G : Graph n m) (hG : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin m × Fin H) {L : ℝ} (hL : 0 < L) :
    ∃ l : ℂ, Tendsto (fun ε : ℝ => G.WD a q ε L) (𝓝[>] 0) (𝓝 l) := by
  cases m with
  | zero =>
    have hbox : ∀ ε' : ℝ, timeBox 0 ε' L = Set.univ := fun ε' =>
      Set.eq_univ_of_forall fun t => ⟨fun e => e.elim0, fun e => e.elim0⟩
    refine ⟨G.WD a q 1 L, tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ε => ?_)⟩
    simp only [Graph.WD, hbox]
  | succ m => exact ⟨_, G.tendsto_WD hG hd ha q hL⟩

end HTProof

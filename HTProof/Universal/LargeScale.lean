module

public import HTProof.Universal.HeatRescale
public import HTProof.Universal.UpperFaces

/-!
# The upper faces of a graph at large scales

Layer U, for D1 in section 7 of `SPEC.md`. Let `Γ` be a connected graph with at least one edge, and
let `d = H + T ≥ 1`. If the test form `a` has compact support in the positions of all vertices, the
integral of `w_Γ[a]` over the face `t_e = L` of the cube `(0, L]^(Γ₁)` tends to zero for `L → ∞`,
for every edge `e` and coefficient by coefficient in the shifts (`Graph.upperFace_large`). So does
the sum of the upper faces (`TestIntegral.upperSum_large`). Nothing is assumed about the exponents
`τ(Γ[S])`.

For the proof let `u_j = t_j / (1 + t_j)` and `κ_j = 1 / (1 + t_j)`. By `Graph.coeff_wD_heat` the
integrand on the face is

  `∏_j κ_j^H (√κ_j)^T · ∏_i κ_(q i) · ∏_(j ≠ e) κ_j`

times the integrand at the times `u` for the test form `exp (∑_j |x_j|²) a`. Here `x_j` is the
difference of the positions of the ends of the edge `j`, and the word `q` lists the edges of the
holomorphic derivatives. The new test form is test data because the support of `a` is compact
(`IsTestData.heatTest`). The times `u` lie in the unit cube, `u_e` is the largest of them, and it is
at least one half for `L ≥ 1`. At such times the new integrand times `∏_j u_j` is at most `C √u_i`
for every edge `i` (`Graph.face_bound_wD_half`). With this bound `tendsto_face_large` gives the
limit.

Compact support in the position of one vertex is not enough. Take a single edge without holomorphic
derivatives, and a form of top degree in the position of one end which does not depend on the other
end. Since the heat kernel has integral one, the integral over the face is, up to a sign, the
integral of the form for every `L`.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Filter Topology

variable {n m k H T : ℕ}

/-- **The integrand on an upper face at times in the unit cube.** Let the time of the edge `e` be
the largest and at least one half. Then the integrand times all the times is at most a constant
times the square root of each of them. -/
theorem Graph.face_bound_wD_half (G : Graph n (m+1)) (hG : G.Connected) (hd : 0 < H+T)
    {a : TestForm n H T} (ha : IsTestData a) (q : Fin k → Fin (m+1) × Fin H) :
    ∃ C : ℝ, ∀ e : Fin (m+1), ∀ u ∈ timeCube (m+1), (∀ j, u j ≤ u e) → 1/2 ≤ u e → ∀ i,
      ‖Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q u)‖ * ∏ j, u j ≤ C * √(u i) := by
  obtain ⟨C, hC0, hC⟩ := G.face_bound_wD hG hd ha q
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1/2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s : ℝ => s * √s ^ (G.tau H T Finset.univ - 1))
    (continuousOn_id.mul (Real.continuous_sqrt.continuousOn.zpow₀ _ fun s hs =>
      .inl (Real.sqrt_pos.mpr (one_half_pos.trans_le hs.1)).ne'))
  refine ⟨C * M, fun e u hu hmax hhalf i => ?_⟩
  have he : 0 < u e ∧ u e ≤ 1 := hu e (Set.mem_univ e)
  have h := hC e u (fun j => (hu j (Set.mem_univ j)).1) hmax he.2 i
  have hs := (le_abs_self _).trans (hM (u e) ⟨hhalf, he.2⟩)
  rw [← Finset.mul_prod_erase _ u (Finset.mem_univ e), mul_left_comm]
  calc u e * (‖Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q u)‖ *
          ∏ j ∈ Finset.univ.erase e, u j)
      ≤ u e * (C * (√(u i) * √(u e) ^ (G.tau H T Finset.univ - 1))) :=
        mul_le_mul_of_nonneg_left h he.1.le
    _ = C * √(u i) * (u e * √(u e) ^ (G.tau H T Finset.univ - 1)) := by ring
    _ ≤ C * √(u i) * M := mul_le_mul_of_nonneg_left hs (mul_nonneg hC0 (Real.sqrt_nonneg _))
    _ = C * M * √(u i) := by ring

/-- **An upper face at large scales.** If the test form has compact support in the positions of all
vertices, the integral over the face on which the time of the edge `e` is `L` tends to zero for
`L → ∞`. -/
theorem Graph.upperFace_large (G : Graph n (m+1)) (hG : G.Connected) (hd : 0 < H+T)
    {a : TestForm n H T} (ha : IsTestData a) (hc : ∃ R : ℝ, ∀ x, (∃ v, R < ‖x v‖) → a x = 0)
    (q : Fin k → Fin (m+1) × Fin H) (e : Fin (m+1)) :
    Tendsto (fun L => G.upperFace a q L e) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := G.face_bound_wD_half hG hd (ha.heatTest hc G.lift fun _ => 1) q
  refine tendsto_face_large e (H := fun _ => H) (T := fun _ => T) (fun _ => hd) (fun i => (q i).1)
    (g := fun t => Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q t)) (fun t ht => ?_) (hC e)
  rw [Grassmann.coeff_univ_θ_mul_eq, Grassmann.coeff_univ_θ_mul_eq, G.coeff_wD_heat a q ht,
    mul_left_comm]

/-- **The upper faces of a graph tend to zero for `L → ∞`**, if the test form has compact support in
the positions of all vertices. -/
theorem TestIntegral.upperSum_large (hd : 0 < H+T) (D : TestIntegral H T) (hD : D.Compact) :
    Tendsto (fun L => D.upperSum L) atTop (𝓝 0) := by
  cases D with
  | vertex a ha => exact tendsto_const_nhds
  | edges G hg a ha q =>
    have h := tendsto_finsetSum Finset.univ fun e _ => G.upperFace_large hg hd ha hD q e
    rwa [Finset.sum_const_zero] at h

end HTProof
end

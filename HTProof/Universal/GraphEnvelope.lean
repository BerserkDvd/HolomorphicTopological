module

public import HTProof.Universal.GraphCurrentIter
public import HTProof.Universal.GraphIntegral

/-!
# Envelopes along auxiliary edges

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

The envelope of a test function is taken to be the Gaussian of an auxiliary graph `A` on the
same vertices, at fixed Schwinger times `τ`: the function `exp(-∑_b |x_b|² / τ_b)`, the sum
over the edges `b` of `A`. An edge of `A` from a vertex to the last vertex, which is at the
origin, pins that vertex; the other edges stand for smooth kernels which join vertices.

* `Graph.append`: the graph with the edges of two graphs on the same vertices.
* `Graph.gaussEnv_append`: if the graph together with the auxiliary graph is connected, the
  envelope times the Gaussian of the graph has a Gaussian bound in all the positions, which is
  the hypothesis `Graph.GaussEnv` of `Graph.exists_norm_integral_ysProd_le`.
* `enveloped_of_support`: a smooth function with bounded derivatives which vanishes unless the
  position of a vertex `v₀` lies in a compact set has the envelope of the graph with the single
  edge from `v₀` to the last vertex. These are the coefficients of the test data of `SPEC.md`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T : ℕ}

/-- The graph with the edges of both graphs: first those of `G`, then those of `A`. -/
def Graph.append {N : ℕ} (G : Graph N m) (A : Graph N mA) : Graph N (m + mA) where
  src := Fin.append G.src A.src
  tgt := Fin.append G.tgt A.tgt
  src_ne_tgt e := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) e
    · rw [Fin.append_left, Fin.append_left]
      exact G.src_ne_tgt i
    · rw [Fin.append_right, Fin.append_right]
      exact A.src_ne_tgt j

theorem Graph.append_src_left {N : ℕ} (G : Graph N m) (A : Graph N mA) (i : Fin m) :
    (G.append A).src (Fin.castAdd mA i) = G.src i := Fin.append_left _ _ i

theorem Graph.append_tgt_left {N : ℕ} (G : Graph N m) (A : Graph N mA) (i : Fin m) :
    (G.append A).tgt (Fin.castAdd mA i) = G.tgt i := Fin.append_left _ _ i

theorem Graph.append_src_right {N : ℕ} (G : Graph N m) (A : Graph N mA) (j : Fin mA) :
    (G.append A).src (Fin.natAdd m j) = A.src j := Fin.append_right _ _ j

theorem Graph.append_tgt_right {N : ℕ} (G : Graph N m) (A : Graph N mA) (j : Fin mA) :
    (G.append A).tgt (Fin.natAdd m j) = A.tgt j := Fin.append_right _ _ j

/-- The quadratic form of the graph with the edges of both graphs is the sum of the two
quadratic forms. -/
theorem Graph.quad_append (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (x : Fin n → Space H T) (t : Fin m → ℝ) (τ : Fin mA → ℝ) :
    (G.append A).quad x (Fin.append t τ) = G.quad x t + A.quad x τ := by
  simp only [Graph.quad, Fin.sum_univ_add, Graph.anchoredDiff_apply, Graph.append_src_left,
    Graph.append_tgt_left, Graph.append_src_right, Graph.append_tgt_right, Fin.append_left,
    Fin.append_right]

/-- **The envelope of an auxiliary graph is admissible.** If the graph together with the
auxiliary graph is connected, the Gaussian of the auxiliary graph times the Gaussian of the
graph has a Gaussian bound in all the positions. -/
theorem Graph.gaussEnv_append (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {τ : Fin mA → ℝ}
    (hτ : ∀ b, 0 < τ b) :
    G.GaussEnv t (fun x : Fin n → Space H T => Real.exp (-A.quad x τ)) := by
  obtain ⟨K, hK, hb⟩ := (G.append A).exists_quadratic_bound (H := H) (T := T) hGA
  obtain ⟨tt, htt⟩ : ∃ tt : Fin (m + mA) → ℝ, tt = Fin.append t τ := ⟨_, rfl⟩
  have htt0 : ∀ e, 0 < tt e := by
    intro e
    rw [htt]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) e
    · rw [Fin.append_left]
      exact ht i
    · rw [Fin.append_right]
      exact hτ j
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, Mx = 1 + ∑ e, tt e := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ e, tt e := Finset.sum_nonneg fun e _ => (htt0 e).le
  have hM0 : 0 < Mx := by
    rw [hMx]
    linarith
  have hle : ∀ e, 0 < tt e ∧ tt e ≤ Mx := fun e => ⟨htt0 e, by
    rw [hMx]
    have h := Finset.single_le_sum (f := tt) (fun e _ => (htt0 e).le) (Finset.mem_univ e)
    linarith⟩
  have hKM : 0 < K ^ 2 * Mx := mul_pos (pow_pos hK 2) hM0
  refine ⟨0, 1 / (K ^ 2 * Mx), 1, one_div_pos.mpr hKM, fun x => ?_⟩
  have h1 := hb Mx tt hM0 hle x
  have h2 : ∑ e, ‖(G.append A).anchoredDiff x e‖ ^ 2 / tt e ≤ (G.append A).quad x tt :=
    Finset.sum_le_sum fun e _ =>
      div_le_div_of_nonneg_right (Space.norm_sq_le_esq _) (htt0 e).le
  have h3 : ‖x‖ ^ 2 ≤ K ^ 2 * Mx * (G.append A).quad x tt :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hKM.le)
  have h4 : 1 / (K ^ 2 * Mx) * ‖x‖ ^ 2 ≤ (G.append A).quad x tt := by
    rw [one_div, inv_mul_le_iff₀ hKM]
    exact h3
  rw [← Real.exp_add, one_mul, zero_mul, zero_sub]
  refine Real.exp_le_exp.mpr ?_
  have hq : (G.append A).quad x tt = G.quad x t + A.quad x τ := by
    rw [htt]
    exact G.quad_append A x t τ
  linarith

/-- The graph with one edge, from the vertex `v₀` to the last vertex. Its Gaussian pins the
position of `v₀` near the origin. -/
def Graph.pin (v₀ : Fin n) : Graph (n + 1) 1 where
  src _ := Fin.castSucc v₀
  tgt _ := Fin.last n
  src_ne_tgt _ := (Fin.castSucc_lt_last v₀).ne

theorem Graph.quad_pin (v₀ : Fin n) (x : Fin n → Space H T) (τ : Fin 1 → ℝ) :
    (Graph.pin v₀).quad x τ = Space.esq (x v₀) / τ 0 := by
  simp [Graph.quad, Graph.anchoredDiff_apply, Graph.pin, anchorPos_castSucc, anchorPos_last]

/-- **Test functions are enveloped.** A smooth function of the positions with bounded
derivatives, which vanishes unless the position of the vertex `v₀` lies in a compact set, has
the envelope of the graph which pins `v₀`. -/
theorem enveloped_of_support {f : (Fin n → Space H T) → ℂ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hbdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) (v₀ : Fin n)
    {Kc : Set (Space H T)} (hKc : IsCompact Kc) (hsupp : ∀ x, x v₀ ∉ Kc → f x = 0)
    {τ : Fin 1 → ℝ} (hτ : 0 < τ 0) :
    Enveloped (fun x : Fin n → Space H T => Real.exp (-(Graph.pin v₀).quad x τ)) f := by
  refine ⟨hsmooth, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hbdd k
  -- the Euclidean square is bounded on the compact set
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ℝ, ∀ ξ ∈ Kc, Space.esq ξ ≤ Rb := by
    obtain ⟨Rb, hRb⟩ := (hKc.image Space.continuous_esq).bddAbove
    exact ⟨Rb, fun ξ hξ => hRb ⟨ξ, hξ, rfl⟩⟩
  have hopen : IsOpen ((fun y : Fin n → Space H T => y v₀) ⁻¹' Kcᶜ) :=
    hKc.isClosed.isOpen_compl.preimage (continuous_apply v₀)
  refine ⟨|C| * Real.exp (Rb / τ 0), fun x => ?_⟩
  simp only [Graph.quad_pin]
  by_cases hx : x v₀ ∈ Kc
  · have h1 : Real.exp (Rb / τ 0) * Real.exp (-(Space.esq (x v₀) / τ 0)) ≥ 1 := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h := div_le_div_of_nonneg_right (hRb (x v₀) hx) hτ.le
      linarith
    calc ‖iteratedFDeriv ℝ k f x‖ ≤ C := hC x
      _ ≤ |C| := le_abs_self C
      _ = |C| * 1 := (mul_one _).symm
      _ ≤ |C| * (Real.exp (Rb / τ 0) * Real.exp (-(Space.esq (x v₀) / τ 0))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ = |C| * Real.exp (Rb / τ 0) * Real.exp (-(Space.esq (x v₀) / τ 0)) := by ring
  · have hev : f =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ?_
      exact hsupp y hy
    have h0 : iteratedFDeriv ℝ k f x = 0 := by
      have h := (hev.iteratedFDeriv ℝ k).eq_of_nhds
      rw [h]
      simp [iteratedFDeriv_fun_zero]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le) (Real.exp_pos _).le

end HTProof

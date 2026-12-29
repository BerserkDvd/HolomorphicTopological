module

public import HTProof.Analysis.BoxTrace
public import HTProof.Universal.GraphBoxLimit

/-!
# Convergence for graphs which are not connected

Layer U, for statement U8 of `SPEC.md`, section 3. The graph `G` need not be connected. Let `A` be
an auxiliary graph with the same vertices and one additional vertex at the origin, such that `G` and
`A` together are connected. Suppose that the coefficients of the test form and their derivatives
have a Gaussian bound along the edges of `A`. Then the integrand is integrable over the times
(`Graph.aux_integrable`), and the amplitude with the lower cutoff `ε` converges for `ε → 0`
(`Graph.aux_cutoff`). The edges of `A` do not enter the amplitude.

* `Graph.compact_cutoff`: the test form is smooth with compact support. Then `A` is the graph
  `Graph.starPins`.
* `Graph.finite_range_cutoff`: the test form has bounded derivatives, and the differences of the
  positions along the edges of `A` are bounded on its support.

In all these integrals the positions are integrated first, at fixed times.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ}

namespace Graph

/-- The graph with one edge from each of the `n` vertices to one additional vertex. -/
def starPins (n : ℕ) : Graph (n+1) n where
  src i := i.castSucc
  tgt _ := Fin.last _
  src_ne_tgt i := i.castSucc_ne_last

/-- Every graph together with the edges of `starPins` is connected. -/
theorem connected_pins (G : Graph n m) :
    (G.lift.append (starPins n)).Connected := by
  have h (i : Fin n) : (G.lift.append (starPins n)).Adj i.castSucc (Fin.last n) :=
    ⟨Fin.natAdd m i, .inl ⟨by rw [append_src_right]; rfl,by rw [append_tgt_right]; rfl⟩⟩
  have f (i : Fin (n+1)) :
      Relation.ReflTransGen (G.lift.append (starPins n)).Adj i (Fin.last n) := by
    induction i using Fin.lastCases with
    | last => exact .refl
    | cast j => exact .single (h j)
  intro i j
  refine (f i).trans ?_
  induction j using Fin.lastCases with
  | last => exact .refl
  | cast j =>
    obtain ⟨e,he⟩ := h j
    exact .single ⟨e,he.symm⟩

/-- A smooth function with compact support and its derivatives are bounded by multiples of `e^(-g)`,
for every continuous function `g`. -/
theorem envelope_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    {g : E → ℝ} (hg : Continuous g) : Enveloped (fun x => Real.exp (-g x)) f := by
  refine ⟨hs,fun j => ?_⟩
  have hh : HasCompactSupport (fun x => ‖iteratedFDeriv ℝ j f x‖ * Real.exp (g x)) :=
    (hc.iteratedFDeriv (𝕜 := ℝ) j).norm.mul_right (f' := fun x => Real.exp (g x))
  obtain ⟨C,hC⟩ := hh.exists_bound_of_continuous
    ((hs.continuous_iteratedFDeriv (by simp)).norm.mul hg.rexp)
  refine ⟨C,fun x => ?_⟩
  rw [← mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_neg, inv_inv]
  exact (le_abs_self _).trans (hC x)

variable {a : Form (Fin n → Space H T) (PosDir n H T)}
variable {r : ℕ} (A : Graph (n+1) r) {τ : Fin r → ℝ}

/-- **The integral over the positions is integrable over the times in `(0, L]`**, if the test form
has a Gaussian bound along the edges of `A`, and `G` and `A` together are connected. -/
theorem aux_integrable (G : Graph n (m+1)) (hd : 0 < H+T)
    (hG : (G.lift.append A).Connected) (ht : ∀ e, 0 < τ e)
    (ha : ∀ I, Enveloped (fun x => Real.exp (-A.quad x τ)) (Form.coeff I a))
    (q : Fin k → Fin (m+1) × Fin H) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t => Grassmann.coeff Finset.univ (G.wD a q t)) (cube _ L) := by
  by_cases h : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
  · rw [G.wD_eq_wA]
    exact G.lift.integrableOn_coeff_univ_wA A hG ht ha
      (G.tau_lift_nonneg hd h) q hL
  · push Not at h
    obtain ⟨S,hS,ht⟩ := h
    refine (integrableOn_zero (μ := volume) (s := cube _ L)).congr_fun ?_
      (measurableSet_region _ _)
    intro t hu
    simp only [G.wD_eq_zero hd S hS ht a q (fun i => (hu i (Set.mem_univ _)).1),map_zero]

/-- **The amplitude with the lower cutoff `ε` converges for `ε → 0`**, if the test form has a
Gaussian bound along the edges of `A`, and `G` and `A` together are connected. -/
theorem aux_cutoff (G : Graph n m) (hd : 0 < H+T)
    (hG : (G.lift.append A).Connected) (ht : ∀ e, 0 < τ e)
    (ha : ∀ I, Enveloped (fun x => Real.exp (-A.quad x τ)) (Form.coeff I a))
    (q : Fin k → Fin m × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => G.WD a q ε L) (𝓝[>] 0) (𝓝 (G.WL a q L)) := by
  cases m with
  | zero =>
    have he (ε : ℝ) : timeBox 0 ε L = cube (Fin 0) L := by
      ext t
      simp [timeBox,cube,region,Set.mem_Icc]
    simp only [WD,he]
    exact tendsto_const_nhds
  | succ m => exact tendsto_setIntegral_Icc_const (aux_integrable A G hd hG ht ha q hL)

/-- The amplitude converges for every graph, if the test form is smooth with compact support. -/
theorem compact_cutoff (G : Graph n m) (hd : 0 < H+T)
    (hs : ∀ I, ContDiff ℝ (⊤ : ℕ∞) (Form.coeff I a))
    (hc : ∀ I, HasCompactSupport (Form.coeff I a))
    (q : Fin k → Fin m × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => G.WD a q ε L) (𝓝[>] 0) (𝓝 (G.WL a q L)) :=
  aux_cutoff (starPins n) G hd G.connected_pins (fun _ => one_pos)
    (fun I => envelope_compact (hs I) (hc I) ((starPins n).continuous_quad _)) q hL

/-- A function with bounded derivatives has a Gaussian bound along the edges of `A`, if the
differences of the positions along these edges are bounded where it is not zero. -/
theorem finite_range_envelope {f : (Fin n → Space H T) → ℂ}
    (hf : BoundedDerivs f) (R : Fin r → ℝ)
    (hR : ∀ x, f x ≠ 0 → ∀ e, Space.esq (A.anchoredDiff x e) ≤ R e) :
    Enveloped (fun x => Real.exp (-A.quad x (fun _ => 1))) f := by
  refine ⟨hf.1, fun j => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 j
  let B := ∑ e, R e
  have hsub : tsupport f ⊆ {x | A.quad x (fun _ => 1) ≤ B} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le (A.continuous_quad _) continuous_const)
    change A.quad x (fun _ => 1) ≤ B
    unfold quad
    exact Finset.sum_le_sum fun e _ => by simpa using hR x hx e
  refine ⟨|C| * Real.exp B,fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hb : A.quad x (fun _ => 1) ≤ B := hsub hx
    rw [← mul_inv_le_iff₀ (Real.exp_pos _),Real.exp_neg,inv_inv]
    exact mul_le_mul ((hC x).trans (le_abs_self _)) (Real.exp_le_exp.mpr hb)
      (Real.exp_pos _).le (abs_nonneg _)
  · have he : iteratedFDeriv ℝ j f x = 0 :=
      Classical.byContradiction fun h => hx (support_iteratedFDeriv_subset j h)
    rw [he,norm_zero]
    positivity

/-- The amplitude converges, if `G` and `A` together are connected, the test form has bounded
derivatives, and the differences of the positions along the edges of `A` are bounded where it is not
zero. -/
theorem finite_range_cutoff (G : Graph n m) (hd : 0 < H+T)
    (hG : (G.lift.append A).Connected)
    (ha : ∀ I, BoundedDerivs (Form.coeff I a)) (R : Fin r → ℝ)
    (hR : ∀ x, a x ≠ 0 → ∀ e, Space.esq (A.anchoredDiff x e) ≤ R e)
    (q : Fin k → Fin m × Fin H) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => G.WD a q ε L) (𝓝[>] 0) (𝓝 (G.WL a q L)) := by
  refine aux_cutoff A G hd hG (fun _ => one_pos)
    (fun I => A.finite_range_envelope (ha I) R ?_) q hL
  intro x hx
  exact hR x (fun h => hx (by simp [Form.coeff,h]))

end Graph
end HTProof
end

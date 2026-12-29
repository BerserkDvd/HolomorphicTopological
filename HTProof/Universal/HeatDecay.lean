module

public import HTProof.Analysis.SmoothExhaustion
public import HTProof.Universal.AuxiliaryHeatCutoff
public import HTProof.Universal.HeatIntegrand
public import HTProof.Universal.HeatMajorant

/-!
# Test forms which decay along auxiliary edges

Layer U, for statements U8 (section 3) and D8 (section 7) of `SPEC.md`. A graph `G` need not be
connected. A test form decays along auxiliary edges, if its coefficients and their derivatives have
a Gaussian bound along the edges of a second graph, with the same vertices and one additional vertex
at the origin, and the two graphs together are connected (`Graph.Decay`).

* `Graph.Decay.position`: at positive times the integrand is integrable over the positions.
* `Graph.Decay.times`: the integral over the positions is integrable over the times in `(0, L]`.
* `Graph.Decay.bound`: it is bounded by a multiple of the function `Graph.heatMajorant` of the
  times.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

open BoxTrace SmoothFamily

variable {n m H T k : ℕ} {G : Graph n m} {a : TestForm n H T}
  (p : Fin k → Fin m × Fin H) {L : ℝ}

/-- **The test form `a` decays along auxiliary edges**: there are a graph `D`, with the vertices of
`G` and one additional vertex at the origin, and positive times of its edges, such that `G` and `D`
together are connected, and the coefficients of `a` and their derivatives are bounded by multiples
of the Gaussian factor of `D`. -/
def Decay (G : Graph n m) (a : TestForm n H T) : Prop :=
  ∃ r : ℕ, ∃ D : Graph (n+1) r, ∃ τ : Fin r → ℝ,
    (G.lift.append D).Connected ∧ (∀ e, 0 < τ e) ∧
    ∀ I, Enveloped (fun x => Real.exp (-D.quad x τ)) (Form.coeff I a)

variable (ha : G.Decay a)
include ha

/-- For a test form which decays along auxiliary edges the integrand is integrable over the
positions, at positive times. -/
theorem Decay.position {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Integrable (G.heatPosition a p t) := by
  obtain ⟨_,D,_,hD,hτ,h⟩ := ha
  have hi := G.lift.gauss1_test D hD hτ h
    (Grassmann.coeff Finset.univ ∘ₗ fibreMap n m H T) p
  unfold heatPosition
  simp only [heatEval_apply]
  exact hi.integrable_fibre ht

variable (hd : 0 < H+T) (hL : 0 < L)
include hd hL

/-- For a test form which decays along auxiliary edges the integral over the positions is integrable
over the times in `(0, L]`. -/
theorem Decay.times : IntegrableOn (G.heatTop a p) (cube _ L) := by
  obtain ⟨_,D,_,hD,hτ,h⟩ := ha
  cases m with
  | zero => exact Integrable.of_finite
  | succ m => exact aux_integrable D G hd hD hτ h p hL

/-- For a test form which decays along auxiliary edges the integral over the positions is bounded by
a multiple of the function `heatMajorant` of the times in `(0, L]`. -/
theorem Decay.bound :
    ∃ C : ℝ, ∀ t ∈ cube _ L, ‖G.heatTop a p t‖ ≤ C * heatMajorant t := by
  cases m with
  | zero =>
    refine ⟨‖G.heatTop a p 0‖,fun t _ => ?_⟩
    rw [Subsingleton.elim t 0]
    simp [heatMajorant]
  | succ m =>
    by_cases h : ∀ S : Finset (Fin n), 2 ≤ S.card → 0 ≤ G.tau H T S
    · obtain ⟨_,D,_,hD,hτ,hb⟩ := ha
      obtain ⟨C,_,hC⟩ := G.lift.norm_coeff_univ_wA_le D hD hτ hb
        (G.tau_lift_nonneg hd h) p hL
      refine ⟨C,fun t ht => ?_⟩
      rw [heatTop,wD_eq_wA]
      simpa only [heatMajorant,Nat.cast_add,Nat.cast_one] using hC t ht
    · push Not at h
      obtain ⟨S,hS,h⟩ := h
      refine ⟨0,fun t ht => ?_⟩
      rw [heatTop,G.wD_eq_zero hd S hS h _ _ (fun i => (ht i trivial).1),map_zero,norm_zero,zero_mul]

end HTProof.Graph
end

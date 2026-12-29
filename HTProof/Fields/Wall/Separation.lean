module

public import HTProof.Fields.AwayTests
public import HTProof.Fields.Faithfulness
public import HTProof.Fields.ParameterCoefficient
public import HTProof.Fields.Wall.SideIntegral

/-!
# Test fields separate the two half spaces and the wall

Layer F, F3 for a wall, for statement D13 of `SPEC.md`. Let `u₀` and `u₁` be interactions of the
bulk and `v` an interaction on the wall, with coefficients. Suppose that for all test fields the
integral of `u₀` over the half space below the wall, the integral of `u₁` over the half space above
the wall and the integral of `v` over the wall add up to zero, up to fixed nonzero factors. Then all
three are zero (`separate`). So local operators with this property are total derivatives, up to
constants. For the proof test fields with support in one of the half spaces are used.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Wall

open Operator TensorProduct
open scoped Classical

variable {ι κ : Type} {h t k : ℕ}

/-- A probe, translated away from the wall into one of the two half spaces. -/
def sideProbe (odd : ι → Bool) (a : Fin (k+1) → ι) (q : Fin (k+1) × Fin (h+0) → ℂ)
    (above : Bool) : TestField odd (h+0) (t+1) (Probe.Tags (k+1)) (Fin (k+1)) :=
  (Probe.field odd a (t+1) q).translate (0, fun _ => if above = true then 5 else -5)

theorem sideProbe_support (odd : ι → Bool) (a : Fin (k+1) → ι)
    (q : Fin (k+1) × Fin (h+0) → ℂ) (above : Bool) (i : ι) (j : Fin (k+1))
    {x : Space (h+0) (t+1)} (hx : x ∈ tsupport ((sideProbe odd a q above).fn i j)) :
    height x ≠ 0 ∧ decide (0 < height x) = above := by
  let c : Space (h+0) (t+1) := (0, fun _ => if above = true then 5 else -5)
  have h1 : x - c ∈ tsupport ((Probe.field odd a (t+1) q).fn i j) :=
    tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) hx
  have h2 : ‖x - c‖ ≤ 4 := by
    simp only [Probe.field] at h1
    split at h1
    · exact mode_norm_le _ _ _ h1
    · simp at h1
  have h3 := (norm_le_pi_norm (x - c).2 (Fin.last t)).trans ((norm_snd_le _).trans h2)
  rw [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le] at h3
  change -4 ≤ height x - (if above = true then 5 else -5) ∧
    height x - (if above = true then 5 else -5) ≤ 4 at h3
  cases above
  · simp only [Bool.false_eq_true, ite_false] at h3
    exact ⟨by linarith, decide_eq_false (by linarith)⟩
  · simp only [ite_true] at h3
    exact ⟨by linarith, decide_eq_true (by linarith)⟩

/-- The translated probe is zero near the wall. -/
theorem sideProbe_away (odd : ι → Bool) (a : Fin (k+1) → ι) (q : Fin (k+1) × Fin (h+0) → ℂ)
    (above : Bool) (i : ι) (j : Fin (k+1)) :
    Away h t 0 1 ((sideProbe odd a q above).fn i j) := fun _ _ hy hx =>
  (sideProbe_support odd a q above i j hx).1 (hy 0)

variable (G : PairingData ι (h+0) (t+1)) (A : PairingData κ h t)

/-- The integral of the translated probe over the half space which contains its support is the
integral of the probe over the bulk. -/
theorem sideIntegral_probe (a : Fin (k+1) → ι) (q : Fin (k+1) × Fin (h+0) → ℂ) (above r : Bool) :
    G.sideIntegral (sideProbe G.odd a q above) r =
      if r = above then G.integratedClass (Probe.field G.odd a (t+1) q) else 0 := by
  have h1 : G.sideIntegral (sideProbe G.odd a q above) (!above) = 0 :=
    G.sideIntegral_zero _ _ fun i j x hx => by
      rw [(sideProbe_support G.odd a q above i j hx).2]
      cases above <;> simp
  have h2 : G.sideIntegral (sideProbe G.odd a q above) above =
      G.integratedClass (Probe.field G.odd a (t+1) q) := by
    rw [← G.integratedClass_translate _ (0, fun _ => if above = true then 5 else -5)]
    refine Eq.trans ?_ (G.sideIntegral_add _)
    cases above
    · exact ((congrArg (_ + ·) h1).trans (add_zero _)).symm
    · exact ((congrArg (· + _) h1).trans (zero_add _)).symm
  cases r <;> cases above
  exacts [h2, h1, h1, h2]

/-- The integral of the translated probe over the wall is zero. -/
theorem integral_sideProbe (a : Fin (k+1) → ι) (q : Fin (k+1) × Fin (h+0) → ℂ) (above : Bool) :
    integral G.odd A (sideProbe G.odd a q above) (.zero A.odd) = 0 :=
  (theory G.odd A 0).integratedClass_zero _ (test_away _ (sideProbe_away G.odd a q above))

/-- **Test fields separate the two half spaces and the wall.** -/
theorem separate {V : Type} [AddCommGroup V] [Module ℂ V] {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {u₀ u₁ : In G.odd (h+0) ⊗[ℂ] V} {v : Local G.odd A 0 ⊗[ℂ] V}
    (H : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField G.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J),
      c • ((G.sideIntegral φ false).rTensor V u₀ + (G.sideIntegral φ true).rTensor V u₁) +
        c' • (integral G.odd A φ ψ).rTensor V v = 0) : u₀ = 0 ∧ u₁ = 0 ∧ v = 0 := by
  -- a class of the bulk is zero if the integrals of the probes are zero
  have h1 {u : In G.odd (h+0) ⊗[ℂ] V} (hu : ∀ {k : ℕ} (a : Fin (k+1) → ι)
      (q : Fin (k+1) × Fin (h+0) → ℂ),
      (G.integratedClass (Probe.field G.odd a (t+1) q)).rTensor V u = 0) : u = 0 := by
    refine parameterCoeff_ext fun p => G.eq_zero_of_samples _ fun i q _ => ?_
    unfold Probe.sample
    dsimp only
    rw [LinearMap.smul_apply, LinearMap.comp_apply, parameterCoeff_map, hu, map_zero, map_zero,
      smul_zero]
  have e0 : u₀ = 0 := h1 fun a q => by
    simpa [integral_sideProbe, sideIntegral_probe, hc] using
      H (sideProbe G.odd a q false) (.zero A.odd)
  have e1 : u₁ = 0 := h1 fun a q => by
    simpa [integral_sideProbe, sideIntegral_probe, hc] using
      H (sideProbe G.odd a q true) (.zero A.odd)
  refine ⟨e0, e1, parameterCoeff_ext fun p => faithful G.odd A 1 _ fun {σ J} _ _ _ φ ψ => ?_⟩
  have h2 : (integral G.odd A φ ψ).rTensor V v = 0 := by
    simpa [e0, e1, hc'] using H φ ψ
  rw [parameterCoeff_map, h2, map_zero]

end HTProof.Pairing.Defect.Intrinsic.Wall
end

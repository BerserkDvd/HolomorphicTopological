module

public import HTProof.Universal.GraphKirchhoff

/-!
# The flow of a complex potential

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

For any graph, connected or not, with positive Schwinger times, and any complex potential `φ`
on its vertices, the current `(φ(e(0)) - φ(e(1))) / t_e` along an edge is at most twice the sum
over the vertices of the moduli of the net currents out of the vertices
(`Graph.norm_potential_flow_le`). No vertex is singled out and no inverse of the Kirchhoff
operator is chosen.

This is the form of the maximum principle which applies to currents integrated over the
positions against test data: there the net current out of a vertex is the integral of a
holomorphic derivative of the test function.
-/

@[expose] public section

namespace HTProof

open Complex

variable {m : ℕ}

/-- **The maximum principle for the flow of a complex potential.** -/
theorem Graph.norm_potential_flow_le {N : ℕ} (G : Graph N m) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) (φ : Fin N → ℂ) (e : Fin m) :
    ‖(φ (G.src e) - φ (G.tgt e)) / (t e : ℂ)‖
      ≤ 2 * ∑ v, ‖∑ e', ((((if G.src e' = v then (1 : ℝ) else 0)
          - (if G.tgt e' = v then 1 else 0) : ℝ)) : ℂ)
          * ((φ (G.src e') - φ (G.tgt e')) / (t e' : ℂ))‖ := by
  have key : ∀ F : ℂ →ₗ[ℝ] ℝ, (∀ w, |F w| ≤ ‖w‖) →
      |F ((φ (G.src e) - φ (G.tgt e)) / (t e : ℂ))|
        ≤ ∑ v, ‖∑ e', ((((if G.src e' = v then (1 : ℝ) else 0)
            - (if G.tgt e' = v then 1 else 0) : ℝ)) : ℂ)
            * ((φ (G.src e') - φ (G.tgt e')) / (t e' : ℂ))‖ := by
    intro F hF
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin N → ℝ, ψ = fun v => F (φ v) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin m → ℝ, y = fun e' =>
        F ((φ (G.src e') - φ (G.tgt e')) / (t e' : ℂ)) := ⟨_, rfl⟩
    have hFdiv : ∀ (w : ℂ) (r : ℝ), F (w / (r : ℂ)) = F w / r := fun w r => by
      have h1 : w / (r : ℂ) = r⁻¹ • w := by
        rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
      rw [h1, map_smul, smul_eq_mul, div_eq_inv_mul]
    have hyψ : ∀ e', y e' = (ψ (G.src e') - ψ (G.tgt e')) / t e' := by
      intro e'
      rw [hy, hψ]
      simp only
      rw [hFdiv, map_sub]
    have h1 : ∀ e', 0 ≤ y e' * (ψ (G.src e') - ψ (G.tgt e')) := fun e' => by
      rw [hyψ]
      have h : 0 ≤ (ψ (G.src e') - ψ (G.tgt e')) ^ 2 / t e' :=
        div_nonneg (sq_nonneg _) (ht e').le
      calc (0 : ℝ) ≤ (ψ (G.src e') - ψ (G.tgt e')) ^ 2 / t e' := h
        _ = (ψ (G.src e') - ψ (G.tgt e')) / t e' * (ψ (G.src e') - ψ (G.tgt e')) := by ring
    have h2 : ∀ e', ψ (G.src e') = ψ (G.tgt e') → y e' = 0 := fun e' h => by
      rw [hyψ, h, sub_self, zero_div]
    have hye : y e = F ((φ (G.src e) - φ (G.tgt e)) / (t e : ℂ)) := by rw [hy]
    rw [← hye]
    refine (G.abs_flow_le ψ y h1 h2 e).trans (Finset.sum_le_sum fun v _ => ?_)
    have hsum : ∑ e', ((if G.src e' = v then (1 : ℝ) else 0)
          - (if G.tgt e' = v then 1 else 0)) * y e'
        = F (∑ e', ((((if G.src e' = v then (1 : ℝ) else 0)
            - (if G.tgt e' = v then 1 else 0) : ℝ)) : ℂ)
            * ((φ (G.src e') - φ (G.tgt e')) / (t e' : ℂ))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [hy]
      simp only
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    rw [hsum]
    exact hF _
  have hre := key Complex.reLm fun w => Complex.abs_re_le_norm w
  have him := key Complex.imLm fun w => Complex.abs_im_le_norm w
  have h := Complex.norm_le_abs_re_add_abs_im ((φ (G.src e) - φ (G.tgt e)) / (t e : ℂ))
  simp only [Complex.reLm_coe, Complex.imLm_coe] at hre him
  linarith

end HTProof

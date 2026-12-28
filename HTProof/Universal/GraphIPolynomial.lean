module

public import HTProof.Universal.GraphConverge
public import HTProof.Universal.GraphPolynomial
public import HTProof.Analysis.PolynomialIntegral

/-!
# Statement U6: the coefficients of `I_Γ` in the shifts are polynomials in the momenta

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.I_polynomial`: for a connected Laman graph and a word `q` of length `k` in the shifts,
the integral `∂_z^q I_Γ(λ; 0)` is the value at `λ` of a homogeneous polynomial of degree
`k + H (|Γ_1| - |Γ_0| + 1)`. So `I_Γ(λ; z)` is a formal series in the shifts whose
coefficients are polynomials in the momenta, and each coefficient of each polynomial is a
finite combination of absolutely convergent integrals (`exists_integral_polynomial`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The density on a face is a homogeneous polynomial in the momenta. -/
theorem Graph.faceDensity_polynomial (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (T : ℕ)
    (q : Fin k → Fin (m + 1) × Fin H) (e₀ : Fin (m + 1)) {t' : Fin m → ℝ}
    (ht' : t' ∈ timeCube m) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) ∧
      ∀ lam : Fin n → Fin H → ℂ, G.faceDensity T lam 0 q e₀ t'
        = MvPolynomial.eval (fun i => lam i.1 i.2) P := by
  obtain ⟨P, hP, heval⟩ := G.coeff_omegaD_polynomial hG T (Finset.univ.erase e₀) q
    (faceTimes_pos e₀ ht')
  refine ⟨MvPolynomial.C ((-1 : ℂ) ^ e₀.val) * P, ?_, fun lam => ?_⟩
  · have h := (MvPolynomial.isHomogeneous_C (Fin n × Fin H) ((-1 : ℂ) ^ e₀.val)).mul hP
    simpa using h
  · rw [G.faceDensity_eq, heval lam, map_mul, MvPolynomial.eval_C]

/-- **Statement U6 of `SPEC.md`, the coefficients.** For a connected Laman graph and a word
`q` of length `k` in the shifts, `∂_z^q I_Γ(λ; 0)` is the value at `λ` of a homogeneous
polynomial of degree `k + H (m + 1) - H n`. -/
theorem Graph.I_polynomial (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (hL : G.Laman H T)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ P : MvPolynomial (Fin n × Fin H) ℂ, P.IsHomogeneous (k + H * (m + 1) - H * n) ∧
      ∀ lam : Fin n → Fin H → ℂ, G.I T lam 0 q
        = MvPolynomial.eval (fun i => lam i.1 i.2) P := by
  classical
  have hface : ∀ e₀ : Fin (m + 1), ∃ Q : MvPolynomial (Fin n × Fin H) ℂ,
      Q.IsHomogeneous (k + H * (m + 1) - H * n) ∧ ∀ lam : Fin n → Fin H → ℂ,
        ∫ t' in timeCube m, G.faceDensity T lam 0 q e₀ t'
          = MvPolynomial.eval (fun i => lam i.1 i.2) Q := by
    intro e₀
    obtain ⟨Pf, hPf⟩ : ∃ Pf : (Fin m → ℝ) → MvPolynomial (Fin n × Fin H) ℂ,
        ∀ t', Pf t' = if h : t' ∈ timeCube m then
          Classical.choose (G.faceDensity_polynomial hG T q e₀ h) else 0 :=
      ⟨_, fun _ => rfl⟩
    have hPfhom : ∀ t', (Pf t').IsHomogeneous (k + H * (m + 1) - H * n) := by
      intro t'
      rw [hPf]
      split_ifs with h
      · exact (Classical.choose_spec (G.faceDensity_polynomial hG T q e₀ h)).1
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have hPfeval : ∀ t' ∈ timeCube m, ∀ lam : Fin n → Fin H → ℂ,
        MvPolynomial.eval (fun i => lam i.1 i.2) (Pf t') = G.faceDensity T lam 0 q e₀ t' := by
      intro t' h lam
      rw [hPf]
      simp only [h, ↓reduceDIte]
      exact ((Classical.choose_spec (G.faceDensity_polynomial hG T q e₀ h)).2 lam).symm
    have hint : ∀ v : Fin n × Fin H → ℂ, Integrable
        (fun t' => MvPolynomial.eval v (Pf t')) (volume.restrict (timeCube m)) := by
      intro v
      have h := G.u6 (T := T) hG hL (fun w a => v (w, a)) 0 q e₀
      refine Integrable.congr h ?_
      refine (ae_restrict_iff' measurableSet_timeCube).mpr
        (Filter.Eventually.of_forall fun t' ht' => ?_)
      exact (hPfeval t' ht' (fun w a => v (w, a))).symm
    obtain ⟨Q, hQ, hQeval⟩ := exists_integral_polynomial (volume.restrict (timeCube m)) _ Pf
      hPfhom hint
    refine ⟨Q, hQ, fun lam => ?_⟩
    rw [← hQeval]
    exact setIntegral_congr_fun measurableSet_timeCube
      fun t' ht' => (hPfeval t' ht' lam).symm
  choose Q hQ hQeval using hface
  refine ⟨∑ e₀, Q e₀, MvPolynomial.IsHomogeneous.sum _ _ _ fun e₀ _ => hQ e₀, fun lam => ?_⟩
  rw [Graph.I, map_sum]
  exact Finset.sum_congr rfl fun e₀ _ => hQeval e₀ lam

end HTProof

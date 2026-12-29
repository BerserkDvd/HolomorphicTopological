module

public import HTProof.Universal.GraphPartialJet
public import HTProof.Universal.SingleVertex

/-!
# A holomorphic total derivative at a single vertex

Layer U, for F3 and D3. At one point the support condition
makes the scalar coefficients compactly supported, so integration
by parts has no boundary term.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Complex

variable {H T : ℕ} {a : TestForm 1 H T}

theorem IsTestData.single_compact (ha : IsTestData a) (I) :
    HasCompactSupport (Form.coeff I a) := by
  obtain ⟨v,K,hK,h⟩ := ha.2.2
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ : Fin 1 => hK)) ?_
  intro x hx i _
  rw [Subsingleton.elim i v]
  by_contra hv
  exact hx (by simp [Form.coeff,h x hv])

theorem integral_single_wirt (ha : IsTestData a) (s) (j : Fin H) :
    Integrable (wirt 0 j (Form.coeff s a)) volume ∧
    (∫ x, wirt 0 j (Form.coeff s a) x) = 0 := by
  let f := Form.coeff s a
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := ha.1 s
  have hc : HasCompactSupport f := ha.single_compact s
  have hint (v : Fin 1 → Space H T) :
      Integrable (fun x => fderiv ℝ f x v) volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hz (v : Fin 1 → Space H T) : (∫ x, fderiv ℝ f x v) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℂ)
      (f := fun _ => (1 : ℂ)) (g := f) (v := v) (by simp) (by simpa using hint v)
      (by simpa using hs.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hs.differentiable (by simp) x)
    simpa using h
  change Integrable (wirt 0 j f) volume ∧ (∫ x, wirt 0 j f x) = 0
  rw [wirt_eq]
  unfold Frame.deriv
  exact ⟨(hint _).add ((hint _).const_mul _), by
    rw [integral_add (hint _) ((hint _).const_mul _),integral_const_mul,hz,hz,mul_zero,add_zero]⟩

theorem vertexIntegral_wirt (ha : IsTestData a) (j : Fin H) :
    vertexIntegral (partialJet (fun _ => 0) [(0,j)] a) = 0 := by
  let c := fun s : Finset (PosDir 1 H T) => Grassmann.coeff ∅ (fibreMap 1 0 H T
    (posEmbed (partialPull (fun _ => (0 : Fin 1)) (Grassmann.monomial s))))
  have he : vertexDensity (partialJet (fun _ => 0) [(0,j)] a) =
      fun x => ∑ s, wirt 0 j (Form.coeff s a) x * c s := by
    funext x
    have hx : x ∘ (fun _ : Fin 1 => 0) = x := funext fun i =>
      congrArg x (Subsingleton.elim 0 i)
    simp only [vertexDensity,partialJet,hx,map_sum,map_smul,smul_eq_mul]
    rfl
  rw [vertexIntegral,he,integral_finsetSum _ (fun s _ =>
    (integral_single_wirt ha s j).1.mul_const (c s))]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [integral_mul_const,(integral_single_wirt ha s j).2,zero_mul]

end HTProof
end

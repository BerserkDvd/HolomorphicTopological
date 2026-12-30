module

public import HTProof.Fields.EffectiveLimit
public import HTProof.Uniform.Master

/-!
# The effective action at small scales

Layer D, for statement M3 of `SPEC.md`, section 8. For `L → 0` the part of the effective action with `b` traces tends
to the integral of the terms of the coupling with `b` words (`action_small`). This integral is a linear function of
the uniform coupling (`wordIntegral`): on a product of `b` words it is the integral of the product of the traces of
the test field, and `ħ²` and the `ν_a` remain in the coefficients (`wordIntegral_words`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Strings.Lines (Typed sizes)
open TestIntegral (regulated effective insertion bare)
open scoped Classical

variable {ι ν A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {odd : ι → Bool} {q : Types ι A} {H T : ℕ}
  {R : Type} [Ring R] [Algebra ℂ R]

/-! ## The integral of a uniform coupling -/

section Integral

variable {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd) (φ : TestField F.odd H T σ J)

/-- The integral of a combination of products of words, as a function of the number of words. -/
def wordsIntegral : Classes odd H →ₗ[ℂ] (ℕ →₀ Grassmann σ) :=
  liftClasses ((Polynomial.lsum fun n => (Finsupp.lsingle n).comp ((F.integratedClass φ).comp
    (F.localClass.comp (evaluate e).toLinearMap))).comp (countWords _).toLinearMap) fun a x => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lsum_apply, Polynomial.sum_def]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [countWords_derivative, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, evaluate_derivative, F.localClass_derivative, map_zero, map_zero]

theorem wordsIntegral_of_count {x : Words odd H} {b : ℕ} (h : countWords _ x = Polynomial.X ^ b * Polynomial.C x) :
    wordsIntegral F e φ (wordClass odd H x) = Finsupp.single b (F.integratedClass φ (F.localClass (evaluate e x))) := by
  rw [wordsIntegral, liftClasses_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, Polynomial.X_pow_mul_C,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

/-- **The integral of a uniform coupling** on a test field with values in matrices, as a function of the number of
traces. -/
def wordIntegral : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] (ℕ →₀ Response σ (Coeff A R)) :=
  (TensorProduct.finsuppLeft ℂ ℂ (Grassmann σ) (Coeff A R) ℕ).toLinearMap.comp ((wordsIntegral F e φ).rTensor _)

theorem wordIntegral_of_count {x : Words odd H} {b : ℕ} (h : countWords _ x = Polynomial.X ^ b * Polynomial.C x)
    (c : Coeff A R) : wordIntegral F e φ (wordClass odd H x ⊗ₜ[ℂ] c) =
      Finsupp.single b (F.integratedClass φ (F.localClass (evaluate e x)) ⊗ₜ[ℂ] c) := by
  rw [wordIntegral, LinearMap.comp_apply, LinearMap.rTensor_tmul, wordsIntegral_of_count F e φ h]
  exact (TensorProduct.finsuppLeft_apply_tmul _ _).trans (Finsupp.sum_single_index (by
    rw [zero_tmul, Finsupp.single_zero]))

/-- The integral of a product of `b` words is that of the product of the traces. -/
theorem wordIntegral_words (L : List (List (Jet ι H))) (c : Coeff A R) :
    wordIntegral F e φ (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) = Finsupp.single L.length (F.integratedClass φ
      (F.localClass ((L.map fun w => (Strings.product (block e) w).trace).prod)) ⊗ₜ[ℂ] c) := by
  rw [wordIntegral_of_count F e φ (countWords_wordProduct _ L), wordProduct, map_list_prod, List.map_map]
  congr 5
  exact List.map_congr_left fun w _ => evaluate_word e w

end Integral

section Family

variable {G : PairingData ι H T} {τ : I → A} [Fintype I] {F : PairingData ν H T} (e : Names q τ G.odd F.odd)
  (φ : TestField F.odd H T σ J)

theorem value_vertexSum (X : TraceWord q H) (c : Coeff A R) :
    Finsupp.single X.words (IntegralSum.value bare (vertexSum e φ X c)) =
      wordIntegral F e φ (X.class' G.odd ⊗ₜ[ℂ] c) := by
  refine Eq.symm ((wordIntegral_of_count F e φ (countWords_traces X.label X.next (tensorJets X.jet)) c).trans ?_)
  refine congrArg (Finsupp.single X.words) ?_
  rw [evaluate_traces F e X.closed, map_sum, map_sum, sum_tmul]
  refine Eq.symm ((traceSum_map _ _ (IntegralSum.value bare).toAddMonoidHom _).trans
    ((traceSum_closed X.closed _).trans (Finset.sum_congr rfl fun p _ => ?_)))
  refine (φ.vertexTerm_bare c _).trans (congrArg (· ⊗ₜ[ℂ] c) ?_)
  exact (F.integratedClass_word φ (X.entry e p)).symm

/-- The integral of a family of products of words is the value of the terms without edges. -/
theorem value_bare (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateSum (IntegralSum.value bare) (f.expansion e φ s N) = s 0 • wordIntegral F e φ (f.sum G.odd) := by
  have h {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t c) (p : Matching (JetWord.owner (lists x))) :
      IntegralSum.value bare (surfaceTerm (R := R) G e φ x t c p) = 0 := by
    unfold surfaceTerm
    split_ifs with hp
    · rw [map_smul]
      refine smul_eq_zero_of_right _ ((traceSum_map _ _ (IntegralSum.value bare).toAddMonoidHom _).trans ?_)
      exact Finset.sum_eq_zero fun r _ => TestField.edgePolynomial_bare _ _ _ _ _ _ _ _
    · exact map_zero _
  unfold TraceFamily.expansion
  simp only [map_add, map_smul, map_sum, evaluateSum_single, h, smul_zero, Finsupp.single_zero, Finset.sum_const_zero,
    add_zero, value_vertexSum, TraceFamily.sum]

end Family

/-! ## The limit -/

/-- **D2 at small scales, for `b` traces.** For `L → 0` the part of the effective action with `b` traces tends to the
integral of the terms of `g` with `b` words. -/
theorem action_small {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible)
    (hq : Opposite q G) (g : Space q G P (H + T)) {τ : I → A} [Fintype I] (φ : TestField (G.matrices q τ).odd H T σ J)
    (b : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (p : Response σ (Coeff A R) →ₗ[ℂ] V) : Tendsto (fun L => p (g.action φ L b)) (𝓝[>] 0)
      (𝓝 (p (wordIntegral (G.matrices q τ) (Names.self G) φ g.val b))) := by
  obtain ⟨f, hf, hg⟩ := g.exists_family
  have h := value_bare (Names.self G) φ f (wickOrder (H + T)) P.bound
  rw [wickOrder_zero, one_smul, hg] at h
  rw [← h]
  refine (IntegralSum.small (f.expansion (Names.self G) φ (wickOrder (H + T)) P.bound b) p hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [action_eq hd hG hq g φ hL hf hg P.nil]
  rfl

end HTProof.Uniform
end

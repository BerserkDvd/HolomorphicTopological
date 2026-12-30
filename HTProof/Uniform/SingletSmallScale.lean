module

public import HTProof.Uniform.SingletAction
public import HTProof.Uniform.SingletParts

/-!
# The effective action with fields without indices at small scales

Layer D, for statements M3 and M8 of `SPEC.md`, section 8. For `L → 0` the part of the effective action with `m` words,
among them `n` singlets, tends to the integral of the terms of the coupling with these numbers (`singletAction_small`).
This integral is a linear function of the uniform coupling (`singletIntegral`): on a product of `n` letters of singlets
and `m - n` words in the other letters it is the integral of the product of the singlets and of the traces of the test
field, and `ħ²` and the `ν_a` remain in the coefficients (`singletIntegral_words`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct Filter Topology
open Strings.Lines (Typed sizes)
open TestIntegral (effective bare)
open scoped Classical

variable {ι ν A I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {odd : ι → Bool} {q : Types ι A} {H T : ℕ}
  {R : Type} [Ring R] [Algebra ℂ R] {o : A}

/-! ## The integral of a uniform coupling -/

section Integral

variable {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd) (φ : TestField F.odd H T σ J)

variable (o) in
/-- **The integral of a uniform coupling** on a test field for the entries of the matrices and the singlets, as a
function of the number `m` of words and of the number `n` of the singlets among them. -/
def singletIntegral : Classes odd H ⊗[ℂ] Coeff A R →ₗ[ℂ] (ℕ × ℕ →₀ Response σ (Coeff A R)) :=
  (TensorProduct.finsuppLeft ℂ ℂ (Grassmann σ) (Coeff A R) (ℕ × ℕ)).toLinearMap.comp ((liftClasses (sortedWords o F e
    fun m n => (Finsupp.lsingle (m, n)).comp (F.integratedClass φ)) (sortedWords_derivative F e _)).rTensor _)

theorem singletIntegral_of_count {x : Words odd H} {m n : ℕ}
    (h : countWords _ x = Polynomial.X ^ m * Polynomial.C x)
    (h' : countSinglets q o odd H x = Polynomial.X ^ n * Polynomial.C x) (c : Coeff A R) :
    singletIntegral o F e φ (wordClass odd H x ⊗ₜ[ℂ] c) =
      Finsupp.single (m, n) (F.integratedClass φ (F.localClass (evaluate e x)) ⊗ₜ[ℂ] c) := by
  rw [singletIntegral, LinearMap.comp_apply, LinearMap.rTensor_tmul, liftClasses_apply,
    sortedWords_of_count F e _ h h']
  exact (TensorProduct.finsuppLeft_apply_tmul _ _).trans (Finsupp.sum_single_index (by
    rw [zero_tmul, Finsupp.single_zero]))

/-- The integral of a product of words is that of the product of the traces. The trace of a singlet is its only entry,
if there is one index of the type `o`. -/
theorem singletIntegral_words (L : List (List (Jet ι H))) (c : Coeff A R) :
    singletIntegral o F e φ (wordClass odd H (wordProduct _ L) ⊗ₜ[ℂ] c) =
      Finsupp.single (L.length, (L.map fun w => w.countP fun j => q.src j.1 = o).sum) (F.integratedClass φ
        (F.localClass ((L.map fun w => (Strings.product (block e) w).trace).prod)) ⊗ₜ[ℂ] c) := by
  rw [singletIntegral_of_count F e φ (countWords_wordProduct _ L) (countLetters_wordProduct _ _ L), wordProduct,
    map_list_prod, List.map_map]
  congr 5
  exact List.map_congr_left fun w _ => evaluate_word e w

end Integral

section Family

variable {G : PairingData ι H T} {τ : I → A} [Fintype I] {F : PairingData ν H T} (e : Names q τ G.odd F.odd)
  (φ : TestField F.odd H T σ J)

variable (o) in
theorem value_vertexSinglets (X : TraceWord q H) (c : Coeff A R) :
    Finsupp.single (X.words, singlets o (q.src ∘ X.label)) (IntegralSum.value bare (vertexSum e φ X c)) =
      singletIntegral o F e φ (X.class' G.odd ⊗ₜ[ℂ] c) := by
  refine Eq.symm ((singletIntegral_of_count F e φ (countWords_traces X.label X.next (tensorJets X.jet))
    (countSinglets_traces X.label X.next (tensorJets X.jet)) c).trans ?_)
  refine congrArg (Finsupp.single _) ?_
  rw [evaluate_traces F e X.closed, map_sum, map_sum, sum_tmul]
  refine Eq.symm ((traceSum_map _ _ (IntegralSum.value bare).toAddMonoidHom _).trans
    ((traceSum_closed X.closed _).trans (Finset.sum_congr rfl fun p _ => ?_)))
  refine (φ.vertexTerm_bare c _).trans (congrArg (· ⊗ₜ[ℂ] c) ?_)
  exact (F.integratedClass_word φ (X.entry e p)).symm

variable (o) in
/-- The integral of a family of products of words is the value of the terms without edges. -/
theorem value_bare_singlets (f : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateParts (IntegralSum.value bare) (f.singletExpansion o e φ s N) =
      s 0 • singletIntegral o F e φ (f.sum G.odd) := by
  have h {n : ℕ} (x : Fin (n + 1) → TraceWord q H) (t c) (p : Matching (JetWord.owner (lists x))) :
      IntegralSum.value bare (surfaceTerm (R := R) G e φ x t c p) = 0 := by
    unfold surfaceTerm
    split_ifs with hp
    · rw [map_smul]
      refine smul_eq_zero_of_right _ ((traceSum_map _ _ (IntegralSum.value bare).toAddMonoidHom _).trans ?_)
      exact Finset.sum_eq_zero fun r _ => TestField.edgePolynomial_bare _ _ _ _ _ _ _ _
    · exact map_zero _
  unfold TraceFamily.singletExpansion
  simp only [map_add, map_smul, map_sum, evaluateParts_single, h, smul_zero, Finsupp.single_zero,
    Finset.sum_const_zero, add_zero, value_vertexSinglets o, TraceFamily.sum]

end Family

/-! ## The limit -/

/-- The integral commutes with the value at `ν_o = 1`. -/
theorem partsAtOne_integral {τ : I → A} [Fintype I] (F : PairingData ν H T) (e : Names q τ odd F.odd)
    (φ : TestField F.odd H T σ J) (y : Classes odd H ⊗[ℂ] Coeff A R) :
    partsAtOne o (singletIntegral o F e φ y) = singletIntegral o F e φ (mapAtOne o y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x c =>
    refine Finsupp.ext fun z => ?_
    change mapAtOne o (singletIntegral o F e φ (x ⊗ₜ[ℂ] c) z) = _
    rw [LinearMap.lTensor_tmul, singletIntegral, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    refine (congrArg (mapAtOne o) (TensorProduct.finsuppLeft_apply_tmul_apply _ c z)).trans ?_
    exact (TensorProduct.finsuppLeft_apply_tmul_apply _ _ z).symm

/-- **D2 at small scales, for `m` words and `n` singlets.** For `L → 0` the part of the effective action with `m` words,
among them `n` singlets, tends to the integral of the terms of `g` with these numbers. -/
theorem singletAction_small {G : PairingData ι H T} {P : Parameters R} (hd : 0 < H + T) (hG : G.fields.Compatible)
    (hq : Opposite q G) (g : SingletSpace q o G P (H + T)) {τ : I → A} [Fintype I]
    (φ : TestField (G.matrices q τ).odd H T σ J) (x : ℕ × ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] (p : Response σ (Coeff A R) →ₗ[ℂ] V) :
    Tendsto (fun L => p (g.action φ L x)) (𝓝[>] 0)
      (𝓝 (p (singletIntegral o (G.matrices q τ) (Names.self G) φ g.val x))) := by
  obtain ⟨f, hf, -, -, hg⟩ := g.exists_family
  have h := value_bare_singlets o (Names.self G) φ f (wickOrder (H + T)) P.bound
  rw [wickOrder_zero, one_smul, hg] at h
  have h1 : mapAtOne o g.val = g.val := congrArg Subtype.val g.toSpace_atOne
  rw [← h1, ← partsAtOne_integral, ← h]
  refine (IntegralSum.small (f.singletExpansion o (Names.self G) φ (wickOrder (H + T)) P.bound x)
    (p.comp (mapAtOne o)) hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  rw [singletAction_eq hd hG hq g φ hL hf hg P.nil]
  rfl

end HTProof.Uniform
end

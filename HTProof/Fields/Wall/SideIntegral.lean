module

public import HTProof.Fields.InteractionClass
public import HTProof.Universal.ExternalJets
public import HTProof.Universal.Wall.HalfSpaceIntegral

/-!
# Integration over a half space

Layer F, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall is where the last
real coordinate is zero. `sideIntegral φ s` is the integral of a local operator, evaluated on the
test field `φ`, over the half space below the wall (`s = false`) or above it (`s = true`). It is a
linear map on interactions: the integral of a total derivative is zero, because all derivatives in
the operators are along the wall, and constant terms are left out. More generally `stepIntegral s φ`
is the integral with the step function which is `s false` below the wall and `s true` above it. On a
word it is the value of the graph with a single vertex (`stepIntegral_word`).

The integrals over the two half spaces add up to the integral over the bulk (`sideIntegral_add`).
The integral over one of them is zero if the test field has its support in the other one
(`sideIntegral_zero`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph Operator TensorProduct JetWord
open scoped Classical

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t k : ℕ} (s : Bool → ℂ)

/-! ### Polynomials in the derivatives of the letters -/

/-- The integral with a step function of a polynomial in the derivatives of the letters. -/
def stepJet (a : TestForm k (h+0) (t+1)) : Jets (Fin k) (h+0) →ₗ[ℂ] ℂ :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    stepVertex s (partialJet (fun _ => 0) (Finsupp.toMultiset d).toList a)

theorem stepJet_monomial (a : TestForm k (h+0) (t+1)) (d : Fin k × Fin (h+0) →₀ ℕ) :
    stepJet s a (monomial d 1) =
      stepVertex s (partialJet (fun _ => 0) (Finsupp.toMultiset d).toList a) :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

theorem monomial_eq_smul (d : Fin k × Fin h →₀ ℕ) (c : ℂ) :
    monomial d c = c • monomial d (1 : ℂ) := by rw [← map_smul, smul_eq_mul, mul_one]

section Jets

variable {a : TestForm k (h+0) (t+1)} (ha : IsTestData a)

include ha

theorem stepJet_variables (l : List (Fin k × Fin (h+0))) :
    stepJet s a (variablesOf l) = stepVertex s (partialJet (fun _ => 0) l a) := by
  obtain ⟨d, hd, h1⟩ := variablesOf_monomial l
  rw [hd, stepJet_monomial, partialJet_perm ha h1]

/-- The integral over a half space of a total derivative is zero. -/
theorem stepJet_total (j : Fin (h+0)) (P : Jets (Fin k) (h+0)) : stepJet s a (total j * P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [mul_add, map_add, hp, hq, zero_add]
  | monomial d c =>
    let l := (Finsupp.toMultiset d).toList
    have h1 := stepVertex_wirt s (ha.partialJet (fun _ => (0 : Fin 1)) l) j
    rw [partialJet_chain ha, stepVertex_sum s _ _ fun i => (ha.partialJet _ _).partialJet _ _,
      Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _] at h1
    have h2 : total j * variablesOf l = ∑ i : Fin k, variablesOf (l ++ [(i, j)]) := by
      rw [total, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [variablesOf, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_singleton]
      exact mul_comm _ _
    rw [monomial_eq_smul, mul_smul_comm, map_smul, ← variablesOf_list d, h2, map_sum]
    refine smul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1)
    rw [stepJet_variables s ha, partialJet_twice]
    rfl

/-- The integral for the letters in another order. -/
theorem stepJet_move (τ : Equiv.Perm (Fin k)) (c : ℂ) (hb : IsTestData (c • permForm τ a))
    (P : Jets (Fin k) (h+0)) :
    stepJet s (c • permForm τ a) (rename (Prod.map τ id) P) = c * stepJet s a P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add, map_add, h, h', map_add, mul_add]
  | monomial p z =>
    let q := (Finsupp.toMultiset p).toList
    have he : rename (Prod.map τ id) (variablesOf q) = variablesOf (q.map (Prod.map τ id)) := by
      simp [variablesOf, map_list_prod, Function.comp_def]
    rw [monomial_eq_smul, ← variablesOf_list p, map_smul, map_smul, map_smul, he,
      stepJet_variables s hb, stepJet_variables s ha, partialJet_scale _ (ha.permForm τ)]
    have hp := partialJet_permForm τ (fun _ => (0 : Fin 1)) ha q
    rw [show ((fun _ => (0 : Fin 1)) ∘ τ.symm) = (fun _ => 0) from rfl] at hp
    rw [hp, stepVertex_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

end Jets

namespace TestField

variable {odd : ι → Bool} (φ : TestField odd (h+0) (t+1) σ J) (a : Fin k → ι)

/-- The integral with a step function of the letters `a` on the test field. -/
def stepJets : Jets (Fin k) (h+0) →ₗ[ℂ] Grassmann σ :=
  ∑ j : Fin k → J, (stepJet s (φ.separated a j)).smulRight (φ.coefficient a j)

theorem stepJets_apply (P : Jets (Fin k) (h+0)) : φ.stepJets s a P =
    ∑ j : Fin k → J, stepJet s (φ.separated a j) P • φ.coefficient a j := by
  simp [stepJets, LinearMap.sum_apply]

theorem stepJets_move (hk : 0 < k) (τ : Equiv.Perm (Fin k)) (P : Jets (Fin k) (h+0)) :
    φ.stepJets s (a ∘ τ.symm) (rename (Prod.map τ id) P) =
      letterSign (oddPlaces odd a) τ • φ.stepJets s a P := by
  rw [stepJets_apply, stepJets_apply, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl J)) _ _ fun j => ?_
  rw [show Equiv.arrowCongr τ (Equiv.refl J) j = j ∘ τ.symm from rfl,
    φ.separated_move a j τ, stepJet_move s (φ.separated_regular a hk j) τ _
      (by rw [← φ.separated_move]; exact φ.separated_regular _ hk _)]
  by_cases hn : ∀ i, φ.fn (a i) (j i) ≠ 0
  · rw [φ.coefficient_move a j τ hn, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    linear_combination -(stepJet s (φ.separated a j) P * letterSign (oddPlaces odd a) τ) *
      letterSign_sq (φ.oddForms a j) τ
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    have h1 : stepJet s (φ.separated a j) P = 0 := by
      have h2 := φ.separated_regular a hk j
      rw [φ.separated_zero a j i hi] at h2 ⊢
      have h3 := stepJet_move s h2 (Equiv.refl _) 0 (by simpa using h2) P
      have h4 : Prod.map (⇑(Equiv.refl (Fin k))) (id : Fin (h+0) → Fin (h+0)) = id := rfl
      simp only [zero_smul, zero_mul, h4, rename_id, AlgHom.id_apply] at h3
      exact h3
    rw [h1, zero_smul, smul_zero, mul_zero, zero_smul]

end TestField

/-! ### The integral as a linear map on interactions -/

namespace Operator.PairingData

variable (G : PairingData ι (h+0) (t+1)) (φ : TestField G.odd (h+0) (t+1) σ J)

/-- The rule for the integration with a step function. -/
def stepRule : SymbolRule G.odd (h+0) (Grassmann σ) where
  act := fun {k} a => if 0 < k then φ.stepJets s a else 0
  swap := by
    intro k a u i j hij
    have he := φ.stepJets_move s a (Fin.pos i) (Equiv.swap i j) (tensorJets u)
    rw [Equiv.symm_swap, adjacentSign G.odd a i j hij] at he
    rw [ite_eq_left (Fin.pos i), ite_eq_left (Fin.pos i), ← rename_tensorJets, Equiv.symm_swap]
    exact he
  total_zero := by
    intro k a p P
    split
    · rename_i hk
      rw [TestField.stepJets_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [stepJet_total s (φ.separated_regular a hk j), zero_smul]
    · rfl

/-- **The integral with a step function**, which is `s false` below the wall and `s true` above it,
as a linear map on interactions. -/
def stepIntegral : In G.odd (h+0) →ₗ[ℂ] Grassmann σ := descend (G := G) (G.stepRule s φ)

theorem stepIntegral_wordClass (x : JetWord ι (h+0)) :
    G.stepIntegral s φ (G.wordClass x) = φ.stepJets s x.label (tensorJets x.jet) := by
  rw [stepIntegral, descend_word]
  simp only [stepRule, ite_eq_left x.pos]

/-- **The integral of a word with a step function** is the value of the graph with a single
vertex. -/
theorem stepIntegral_word {I : TestIntegral (h+0) (t+1) → ℂ}
    (hI : ∀ a ha, I (.vertex a ha) = stepVertex s a) (r : R) (x : JetWord ι (h+0)) :
    IntegralSum.value I (φ.vertexTerm r x) = G.stepIntegral s φ (G.wordClass x) ⊗ₜ[ℂ] r := by
  rw [stepIntegral_wordClass]
  conv_rhs => rw [(tensorJets x.jet).as_sum, map_sum, TensorProduct.sum_tmul]
  simp only [TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul,
    IntegralSum.value_single, hI]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [monomial_eq_smul, map_smul, TestField.stepJets_apply, ← TensorProduct.smul_tmul',
    TensorProduct.sum_tmul]
  simp only [stepJet_monomial, ← TensorProduct.smul_tmul']
  rfl

/-- **The integral over a half space**, as a linear map on interactions: over the space below the
wall for `above = false`, and over the space above the wall for `above = true`. The density is
evaluated on the test field `φ`. -/
def sideIntegral (above : Bool) : In G.odd (h+0) →ₗ[ℂ] Grassmann σ :=
  G.stepIntegral (fun r => if r = above then 1 else 0) φ

/-- **The integrals over the two half spaces add up to the integral over the bulk.** -/
theorem sideIntegral_add :
    G.sideIntegral φ false + G.sideIntegral φ true = G.integratedClass φ := by
  refine G.wordClass_ext fun x => ?_
  rw [LinearMap.add_apply, sideIntegral, sideIntegral, stepIntegral_wordClass,
    stepIntegral_wordClass, G.integratedClass_word, TestField.integrateWord_eq,
    TestField.stepJets_apply, TestField.stepJets_apply, TestField.integrateJets_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul, ← LinearMap.add_apply]
  refine congrArg (· • _) (LinearMap.congr_fun ((basisMonomials _ ℂ).ext fun d => ?_) _)
  rw [coe_basisMonomials, LinearMap.add_apply, stepJet_monomial, stepJet_monomial,
    vertexJet_monomial, ← stepVertex_add _ _ ((φ.separated_regular x.label x.pos j).partialJet _ _),
    ← stepVertex_one]
  exact congrArg (stepVertex · _) (funext fun r => by cases r <;> simp)

/-- The integral over a half space is zero if the test field has its support in the other one. -/
theorem sideIntegral_zero (above : Bool)
    (hφ : ∀ i j x, x ∈ tsupport (φ.fn i j) → decide (0 < height x) ≠ above) :
    G.sideIntegral φ above = 0 := by
  refine G.wordClass_ext fun w => ?_
  rw [sideIntegral, stepIntegral_wordClass, TestField.stepJets_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : stepJet (fun r => if r = above then 1 else 0) (φ.separated w.label j) = 0 := by
    refine (basisMonomials _ ℂ).ext fun d => ?_
    rw [coe_basisMonomials, stepJet_monomial, stepVertex_eq]
    refine (MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)).trans
      (MeasureTheory.integral_zero _ _)
    by_cases hx : decide (0 < height (x 0)) = above
    · have h2 : HTProof.partialJet (fun _ => (0 : Fin 1)) (Finsupp.toMultiset d).toList
          (φ.separated w.label j) x = 0 :=
        partialJet_separated_zero (fun i => φ.fn (w.label i) (j i)) _ _ _ x ⟨0, w.pos⟩
          fun hn => hφ _ _ _ hn hx
      rw [vertexDensity, h2, map_zero, map_zero, map_zero, mul_zero]
    · rw [ite_eq_right hx, zero_mul]
  rw [h1, LinearMap.zero_apply, zero_smul]

end Operator.PairingData

end HTProof.Pairing
end

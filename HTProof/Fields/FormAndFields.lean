module

public import HTProof.Fields.FeynmanSums
public import HTProof.Fields.PinnedEta
public import HTProof.Fields.VariedLetters
public import HTProof.Universal.FirstPosition

/-!
# Integrals of a form times a product of fields

Layer F of `SPEC.md`, for statement D21. Let `E` be a form on spacetime with smooth coefficients.
The integral of `E` times the product of the fields `φ^(a 0) φ^(a 1) ⋯`, with holomorphic
derivatives, is `integrateWith`. A letter without parameters and without derivatives in front of a
word gives such an integral, with the form of this letter in front of the other fields
(`integrateWord_cons`). So a background which is prescribed as a form can be read as the component
of a test field. Only the values of `E` on the supports of the fields matter
(`integrateWith_congr`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.TestField

open Graph Grassmann MeasureTheory MvPolynomial Operator JetWord
open Koszul (collect_cons)
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] {odd : ι → Bool} {H T k : ℕ} (φ : TestField odd H T σ J)

/-- The differentials of a word, if the positions of its letters are identified. -/
theorem differentials_pull {n : ℕ} (a : Fin k → ι) (j : Fin k → J) (ρ : Fin k → Fin n) :
    partialPull ρ (φ.differentials a j) =
      orderedProduct fun i => formAt (ρ i) (monomial (φ.forms (a i) (j i))) := by
  rw [differentials, map_orderedProduct]
  exact congrArg orderedProduct (funext fun i => formAt_pull ρ i _)

/-- The test form of a word with one more letter in front, which has no derivatives. -/
theorem remainderForm_cons (e : ι) (a : Fin k → ι) (j₀ : J) (j : Fin k → J)
    (l : List (Fin k × Fin H)) (x : Fin 1 → Space H T) :
    φ.remainderForm (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j : Fin (k+1) → J) (fun _ => 0)
        (l.map (Prod.map Fin.succ id)) x =
      formAt 0 (φ.letterPart e j₀ [] (x 0)) * φ.remainderForm a j (fun _ => 0) l x := by
  let g (z : Fin k → Space H T) : ℂ := ∏ i, φ.fn (a i) (j i) (z i)
  have hs : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_prod fun i _ => (φ.smooth (a i) (j i)).comp (contDiff_apply ℝ _ i)
  have hg : BoundedDerivs g := ⟨hs, fun r => by
    obtain ⟨C, _, hC⟩ := (separated_compact _ fun i =>
      φ.compact (a i) (j i)).exists_bound_iteratedFDeriv hs r
    exact ⟨C, hC r le_rfl⟩⟩
  have h1 : (fun z : Fin (k+1) → Space H T => ∏ i, φ.fn ((Fin.cons e a : Fin (k+1) → ι) i)
      ((Fin.cons j₀ j : Fin (k+1) → J) i) (z i)) =
        fun z => φ.fn e j₀ (z 0) * g (z ∘ Fin.succ) := funext fun z => Fin.prod_univ_succ _
  have h2 : partialPull (fun _ => (0 : Fin 1))
      (φ.differentials (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j)) =
        formAt 0 (monomial (φ.forms e j₀)) * partialPull (fun _ => 0) (φ.differentials a j) := by
    rw [differentials_pull, differentials_pull]
    rfl
  rw [remainderForm, remainderForm, partialJet_separated fun i => φ.smooth (a i) (j i),
    partialJet_separated fun i => φ.smooth _ _, h1, positionWord_succ (φ.smooth e j₀) hg, h2,
    letterPart, map_smul, smul_mul_smul_comm]
  rfl

variable [Fintype σ]

/-- One more letter without parameters in front does not change the coefficient. -/
theorem coefficient_cons {e : ι} (a : Fin k → ι) {j₀ : J} (j : Fin k → J)
    (he : φ.params e j₀ = ∅) :
    φ.coefficient (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j) = φ.coefficient a j := by
  have h1 : (monomial (∅ : Finset σ) : Grassmann σ) = 1 := by simp [monomial_sorted]
  rw [coefficient, collect_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, he, Finset.card_empty, zero_mul, pow_zero, one_smul,
    h1, one_mul]
  rfl

variable [Fintype J]

/-- **The integral of a product of fields with a form in front**: the integral of the form `E` on
spacetime times the product of the fields `φ^(a 0) φ^(a 1) ⋯`, with the holomorphic derivatives in
the polynomial `P`. -/
def integrateWith (E : TestForm 1 H T) (a : Fin k → ι) (P : Jets (Fin k) H) : Grassmann σ :=
  ∑ p ∈ P.support, P.coeff p • ∑ j : Fin k → J, (∫ x, Wick.trace (E x *
    φ.remainderForm a j (fun _ => (0 : Fin 1)) (Finsupp.toMultiset p).toList x)) •
      φ.coefficient a j

theorem integrateWith_smul (c : ℂ) (E : TestForm 1 H T) (a : Fin k → ι) (P : Jets (Fin k) H) :
    φ.integrateWith (fun x => c • E x) a P = c • φ.integrateWith E a P := by
  simp only [integrateWith, smul_mul_assoc, map_smul, smul_eq_mul, integral_const_mul,
    Finset.smul_sum, smul_smul, mul_left_comm]

/-- Only the values of the form on the supports of the fields matter. -/
theorem integrateWith_congr {E E' : TestForm 1 H T} {a : Fin k → ι}
    (h : ∀ x, (∀ i, ∃ j, x 0 ∈ tsupport (φ.fn (a i) j)) → E x = E' x) (P : Jets (Fin k) H) :
    φ.integrateWith E a P = φ.integrateWith E' a P := by
  refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun j _ =>
    congrArg (· • _) (integral_congr_ae (.of_forall fun x => congrArg _ ?_)))
  by_cases hx : ∀ i, x 0 ∈ tsupport (φ.fn (a i) (j i))
  · exact congrArg (· * _) (h x fun i => ⟨j i, hx i⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have h1 : φ.remainderForm a j (fun _ => 0) (Finsupp.toMultiset p).toList x = 0 :=
      partialJet_separated_zero _ _ _ _ _ i hi
    exact (congrArg (E x * ·) h1).trans ((mul_zero _).trans
      ((congrArg (E' x * ·) h1).trans (mul_zero _)).symm)

/-- Other components of the test field do not matter. -/
theorem integrateWith_drop {U : ι → Prop} (E : TestForm 1 H T) {a : Fin k → ι}
    (h : ∀ i, ¬U (a i)) (P : Jets (Fin k) H) :
    (φ.drop U).integrateWith E a P = φ.integrateWith E a P := by
  have h1 (i j) : (φ.drop U).fn (a i) j = φ.fn (a i) j := ite_eq_right (h i)
  simp only [integrateWith, remainderForm, h1]
  rfl

/-- The component of a test field for the letter `i`, as a form in the position of one vertex. The
parameters are left out. So this is meant for components without parameters. -/
def letterForm (i : ι) : TestForm 1 H T := fun x => ∑ j, formAt 0 (φ.letterPart i j [] (x 0))

/-- **A letter in front without parameters and without derivatives** gives its form in front of the
other fields. -/
theorem integrateWord_cons {e : ι} (he : ∀ j, φ.params e j = ∅)
    (a : Fin k → ι) (z : Fin k → MvPolynomial (Fin H) ℂ) :
    φ.integrateWord ⟨k+1, k.succ_pos, Fin.cons e a, Fin.cons 1 z⟩ =
      φ.integrateWith (φ.letterForm e) a (tensorJets z) := by
  let f : Fin k × Fin H → Fin (k+1) × Fin H := Prod.map Fin.succ id
  have hf : Function.Injective f := (Fin.succ_injective k).prodMap Function.injective_id
  have h1 : tensorJets (Fin.cons 1 z : Fin (k+1) → _) = rename f (tensorJets z) := by
    simp only [tensorJets, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, one_mul,
      map_prod, rename_rename]
    rfl
  rw [integrateWord, h1, support_rename_of_injective hf,
    Finset.sum_image (Finsupp.mapDomain_injective hf).injOn, integrateWith]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_rename_mapDomain f hf]
  refine congrArg _ ?_
  have h2 : (Finsupp.toMultiset (p.mapDomain f)).toList.Perm
      ((Finsupp.toMultiset p).toList.map f) := Multiset.coe_eq_coe.mp (by
    rw [Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map])
  generalize (Finsupp.toMultiset p).toList = l at h2
  rw [← (Fin.consEquiv fun _ : Fin (k+1) => J).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 (j₀ : J) := φ.remainder_test (Fin.cons e a : Fin (k+1) → ι) (Fin.cons j₀ j) k.succ_pos
    (fun _ => (0 : Fin 1)) (l.map f)
  have h4 (j₀ : J) : Integrable fun x => Wick.trace (formAt 0 (φ.letterPart e j₀ [] (x 0)) *
      φ.remainderForm a j (fun _ => 0) l x) :=
    (vertex_integrable (h3 j₀)).congr (.of_forall fun x => by
      change _ = Wick.trace _
      rw [← φ.remainderForm_cons e a j₀ j l x]
      simpa [vertexDensity] using Wick.coeff_fibreMap_time (m := 0) _)
  simp only [letterForm, Finset.sum_mul, map_sum]
  rw [integral_finsetSum _ fun j₀ _ => h4 j₀, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  simp only [Fin.consEquiv_apply]
  rw [φ.coefficient_cons a j (he j₀), φ.remainder_perm _ _ k.succ_pos _ h2,
    Wick.vertexIntegral_trace]
  exact congrArg (· • _) (integral_congr_ae (.of_forall fun x => congrArg _
    (φ.remainderForm_cons e a j₀ j l x)))

end HTProof.Pairing.TestField
end

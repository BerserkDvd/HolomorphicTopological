module

public import HTProof.Fields.IntrinsicVolumePermutation
public import HTProof.Fields.IntrinsicVolumeTotals

/-!
# The amplitude of a graph for other numbers of its edges and letters

Layer F, for statement D8 of `SPEC.md`, section 7. The amplitude of a graph with bulk and defect
vertices is a linear function of polynomials in the shifts of the edges and in the derivatives of
the letters which are not paired: `edgeValue` for one test form, `evaluateEdges` for test fields. In
terms of the derivatives of all letters it is `exteriorValue`.

* `edgeValue_transport`: if the edges are renumbered, the amplitude times the sign of the graph
  changes by the sign `suspendedOrder`.
* `exterior_free`: if the remaining letters are renumbered, the amplitude changes by the sign of the
  permutation of the odd letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000

open MvPolynomial Graph Graph.Defect TensorProduct Marked HTProof.Pairing.Defect.Intrinsic.Momentum
variable {n m k l h t r s : ℕ}
section
variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (ρ : Fin k → Fin n) (a : TestForm k (h+r) (t+s)) (L : ℝ)

/-- The amplitude for a product of derivatives: `q` in the shifts of the edges and `u` for the
letters. -/
theorem edgeValue_wordJet (ha : IsTestData a) (q : Fin l → Fin m × Fin (h+r))
    (u : List (Fin k × Fin (h+r))) :
    edgeValue D G E ρ a L (wordJet q (variablesOf u)) = Graph.Defect.Intrinsic.graphValue D G E q (partialJet ρ u a) L := by
  obtain ⟨w,hw⟩ : ∃ w, List.ofFn q = w := ⟨_,rfl⟩
  have hl := congrArg List.length hw
  rw [List.length_ofFn] at hl
  subst l
  have he : q = w.get := List.ofFn_injective (hw.trans (List.ofFn_get w).symm)
  rw [he,← Pairing.edgeSymbol_eq,edgeValue_symbol D G E ρ a L ha]


/-- The amplitude with the sign of the graph after a renumbering `e` of the edges, for one test
form. -/
theorem edgeValue_transport (ha : IsTestData a) (F : Finset (Fin m)) (e : Equiv.Perm (Fin m))
    (he : ∀ i, e i ∈ F ↔ i ∈ E) (had : E ⊆ G.edgeSet D) (U : EdgeJets m (Fin k) (h+r)) :
    (suspendedOrder E e h t r s * sign D F 0 h t r s) *
      edgeValue D (G.permEdges e.symm) F ρ a L (transportEdges e ∅ k (h+r) U) =
    sign D E 0 h t r s * edgeValue D G E ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,mul_add,h,h',map_add,mul_add]
  | monomial p c =>
    have hu : monomial p (1 : ℂ) = wordJet (shiftWord p).get (variablesOf (freeWord p)) := by
      rw [← Pairing.edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,transport_word,map_smul,edgeValue_wordJet D _ _ _ _ L ha,
      edgeValue_wordJet D _ _ _ _ L ha]
    simp only [reflectWord,reflect,Finset.notMem_empty,↓reduceIte,Finset.prod_const_one,
      one_mul,smul_eq_mul]
    rw [mul_left_comm _ c,oriented_volume D G E F e he _ _ had L 0,mul_left_comm c]

variable (τ : Equiv.Perm (Fin k)) {a b : TestForm k (h+r) (t+s)}

/-- If the letters are renumbered by `τ` and the test form is the renumbered one times the number
`c`, the amplitude is multiplied by `c`. -/
theorem edgeValue_free (ha : IsTestData a) (hb : IsTestData b)
    (c : ℂ) (he : b = c • permForm τ a) (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D G E (ρ ∘ τ.symm) b L (freeMove τ m (h+r) U) = c * edgeValue D G E ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',map_add,mul_add]
  | monomial p z =>
    have hu : monomial p (1 : ℂ) = Pairing.edgeSymbol (shiftWord p) (freeWord p) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,freeMove_symbol,edgeValue_symbol D _ _ _ _ L hb,
      edgeValue_symbol D _ _ _ _ L ha,he,partialJet_scale _ (ha.permForm τ),partialJet_permForm _ _ ha,
      Graph.Defect.Intrinsic.graphValue_scale,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- The amplitude of the test form zero is zero. -/
theorem edgeValue_zero (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D G E ρ (0 : TestForm k (h+r) (t+s)) L U = 0 := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,h,h',add_zero]
  | monomial p c =>
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,edgeValue_monomial]
    have hz : partialJet ρ (T := (t+s)) (freeWord p) 0 = 0 := by
      funext x
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [positionWord_zero (f := Form.coeff I (0 : TestForm k (h+r) (t+s)))
        (Filter.Eventually.of_forall fun _ => by simp [Form.coeff]),zero_smul]
    rw [hz,← zero_smul ℂ (0 : TestForm n (h+r) (t+s)),Graph.Defect.Intrinsic.graphValue_scale,zero_mul,smul_zero]


end

variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} {m' k' : ℕ}
  (φ : TestField odd (h+r) (t+s) σ J) (a : Fin k → ι) (ρ : Fin k → Fin (n+1))
  (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m)) (L : ℝ)

variable (hk : 0 < k)
include hk

/-- The amplitude for test fields after a permutation of the remaining letters changes by the sign
of the permutation of the odd letters. -/
theorem evaluateEdges_free (τ : Equiv.Perm (Fin k)) (U : EdgeJets m (Fin k) (h+r)) :
    evaluateEdges φ (a ∘ τ.symm) (ρ ∘ τ.symm) D G E L (freeMove τ m (h+r) U) =
      letterSign (oddPlaces odd a) τ • evaluateEdges φ a ρ D G E L U := by
  rw [evaluateEdges_apply,evaluateEdges_apply,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl J)) _ _ fun j => ?_
  rw [show Equiv.arrowCongr τ (Equiv.refl J) j = j ∘ τ.symm from rfl,
    edgeValue_free _ _ _ _ _ _ (φ.separated_regular a hk j)
      (φ.separated_regular _ hk _) _ (φ.separated_move a j τ)]
  by_cases hn : ∀ i, φ.fn (a i) (j i) ≠ 0
  · rw [φ.coefficient_move a j τ hn,smul_smul,smul_smul,
      (show ∀ x y z : ℂ, x*x = 1 → (x*y)*(x*z) = z*y by
        intro x y z hx
        linear_combination y*z*hx) _ _ _ (letterSign_sq _ _)]
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [φ.separated_zero a j i hi,edgeValue_zero,zero_smul,smul_zero,mul_zero,zero_smul]

/-- **The amplitude after a renumbering `τ` of the remaining letters**, in terms of the derivatives
of all letters. -/
theorem exterior_free (τ : Fin k ≃ Fin k') (b : Fin k' → ι) (ρ₂ : Fin k' → Fin (n+1))
    (hb : ∀ i, b (τ i) = a i) (hr : ∀ i, ρ₂ (τ i) = ρ i)
    (U : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b ρ₂ D G E L (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) U) =
      letterSign (oddPlaces odd a) τ • exteriorValue φ a ρ D G E L U := by
  have he : k = k' := by simpa using Fintype.card_congr τ
  subst k'
  have h₁ : b = a ∘ τ.symm := funext fun i => by simpa using hb (τ.symm i)
  have h₂ : ρ₂ = ρ ∘ τ.symm := funext fun i => by simpa using hr (τ.symm i)
  rw [h₁,h₂]
  simp only [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    freeMove_differences,evaluateEdges_free φ a ρ D G E L hk]


end HTProof.Pairing.Defect.Intrinsic.Transfer
end

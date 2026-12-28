module

public import HTProof.Universal.PositionReindex
public import HTProof.Fields.TransportEdges

/-!
# The limiting integral under a permutation of the free letters

Layer F, for F1 and D3. Apply the chain rule to the test form
before collapse. The scalar in the transformed test will account
for the order of the differential monomials.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph MvPolynomial
open scoped Classical

variable {m n k H T : ℕ} (τ : Equiv.Perm (Fin k))

def freeMove (m H : ℕ) : EdgeJets m (Fin k) H →ₐ[ℂ] EdgeJets m (Fin k) H :=
  rename (Prod.map (Sum.map id τ) id)

theorem freeMove_differences (P : Jets (Letter m (Fin k)) H) :
    differences m (Fin k) H (rename (Prod.map (moveSlots (Equiv.refl _) τ) id) P) =
      freeMove τ m H (differences m (Fin k) H P) := by
  have he : (differences m (Fin k) H).comp
      (rename (Prod.map (moveSlots (Equiv.refl _) τ) id)) =
      (freeMove τ m H).comp (differences m (Fin k) H) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e|e|i,a⟩ <;> simp [differences,freeMove,moveSlots]
  exact DFunLike.congr_fun he P

theorem freeMove_symbol (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H)) :
    freeMove τ m H (edgeSymbol q l) = edgeSymbol q (l.map (Prod.map τ id)) := by
  rw [edgeSymbol,edgeSymbol,map_mul,map_list_prod,map_list_prod,List.map_map,List.map_map,
    List.map_map]
  simp [Function.comp_def,freeMove,shiftVar,freeVar]
  rfl

variable (G : Graph n m) (ρ : Fin k → Fin n) {a b : TestForm k H T} (L : ℝ)

theorem edgeValue_free (ha : IsTestData a) (hb : IsTestData b)
    (c : ℂ) (he : b = c • permForm τ a) (U : EdgeJets m (Fin k) H) :
    edgeValue G (ρ ∘ τ.symm) b L (freeMove τ m H U) = c * edgeValue G ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',map_add,mul_add]
  | monomial p z =>
    have hu : monomial p (1 : ℂ) = edgeSymbol (shiftWord p) (freeWord p) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,freeMove_symbol,edgeValue_symbol _ _ _ _ hb,
      edgeValue_symbol _ _ _ _ ha,he,partialJet_scale _ (ha.permForm τ),partialJet_permForm _ _ ha,
      WL_scale,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem edgeValue_zero (U : EdgeJets m (Fin k) H) :
    edgeValue G ρ (T := T) 0 L U = 0 := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,h,h',add_zero]
  | monomial p c =>
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,edgeValue_monomial]
    have hz : partialJet ρ (T := T) (freeWord p) 0 = 0 := by
      funext x
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [positionWord_zero (f := Form.coeff I (0 : TestForm k H T))
        (Filter.Eventually.of_forall fun _ => by simp [Form.coeff]),zero_smul]
    rw [hz,← zero_smul ℂ (0 : TestForm n H T),WL_scale,zero_mul,smul_zero]

end HTProof.Pairing
end

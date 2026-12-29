module

public import HTProof.Fields.DefectEdgeValue

/-!
# The integral of a graph after reordering its edges and letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). A permutation of the edges and a
reversal of some of them change the integral of a graph by a sign (`edgeValue_transport`). The signs
are those of a graph in the bulk, because all edges carry the propagator of the bulk. A permutation
of the letters changes the integral only by the change of the test form (`edgeValue_free`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}



variable {l : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (D : Finset (Fin n))
  (G : Graph n m) (ρ : Fin k → Fin n) (a : TestForm k (h+r) (t+s)) (L : Λ)

/-- The value of `edgeValue` on a product of derivatives `q` in the shifts of the edges and `u` of
the letters is the graph integral with these derivatives. -/
theorem edgeValue_wordJet (ha : IsTestData a) (q : Fin l → Fin m × Fin (h+r))
    (u : List (Fin k × Fin (h+r))) :
    edgeValue D G ρ a L (wordJet q (variablesOf u)) = graphIntegral D G q (partialJet ρ u a) L := by
  obtain ⟨w,hw⟩ : ∃ w, List.ofFn q = w := ⟨_,rfl⟩
  have hl := congrArg List.length hw
  rw [List.length_ofFn] at hl
  subst l
  have he : q = w.get := List.ofFn_injective (hw.trans (List.ofFn_get w).symm)
  rw [he,← edgeSymbol_eq,edgeValue_symbol D G ρ a L ha]

/-- **The integral changes by a sign if the edges are permuted by `σ` and those in `S` are
reversed.** The derivatives in the shifts are changed accordingly. -/
theorem edgeValue_transport (ha : IsTestData a) (hd : 0 < h+r+(t+s)) (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D ((G.orient S).permEdges σ.symm) ρ a L (transportEdges σ S k (h+r) U) =
      (edgeOrder σ (h+r+(t+s)) * Graph.orientation S (h+r+(t+s))) * edgeValue D G ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',map_add,mul_add]
  | monomial p c =>
    have hu : monomial p (1 : ℂ) = wordJet (shiftWord p).get (variablesOf (freeWord p)) := by
      rw [← edgeSymbol_eq,← differences_withEdges,← edgeLift_monomial,differences_lift]
    have hq : Prod.map σ.symm id ∘ (Prod.map σ id ∘ (shiftWord p).get) = (shiftWord p).get := by
      funext i
      apply Prod.ext <;> simp
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,transport_word,map_smul,edgeValue_wordJet D _ _ _ L ha,
      edgeValue_wordJet D _ _ _ L ha,graphIntegral_permEdges,hq,graphIntegral_orient,edgeOrder_self σ hd,permSign,
      smul_eq_mul,smul_eq_mul,smul_eq_mul]
    linear_combination c * (((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) : ℂ)^(h+r+(t+s)+1) *
      Graph.orientation S (h+r+(t+s)) * graphIntegral D G (shiftWord p).get (partialJet ρ (freeWord p) a) L *
        reflectWord_sq S (shiftWord p).get

variable (τ : Equiv.Perm (Fin k)) {a b : TestForm k (h+r) (t+s)}

/-- Let the letters be permuted by `τ`, and let the test form `b` of the letters in the new order be
`c` times the test form `a` with permuted positions. Then the integral for `b` is `c` times the
integral for `a`. -/
theorem edgeValue_free (ha : IsTestData a) (hb : IsTestData b)
    (c : ℂ) (he : b = c • permForm τ a) (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D G (ρ ∘ τ.symm) b L (freeMove τ m (h+r) U) = c * edgeValue D G ρ a L U := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [map_add,map_add,h,h',map_add,mul_add]
  | monomial p z =>
    have hu : monomial p (1 : ℂ) = edgeSymbol (shiftWord p) (freeWord p) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,map_smul,map_smul,map_smul,freeMove_symbol,edgeValue_symbol D _ _ _ L hb,
      edgeValue_symbol D _ _ _ L ha,he,partialJet_scale _ (ha.permForm τ),partialJet_permForm _ _ ha,
      graphIntegral_scale,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- The integral is zero for the test form zero. -/
theorem edgeValue_zero (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D G ρ (0 : TestForm k (h+r) (t+s)) L U = 0 := by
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
    rw [hz,← zero_smul ℂ (0 : TestForm n (h+r) (t+s)),graphIntegral_scale,zero_mul,smul_zero]

end HTProof.Pairing.Marked
end

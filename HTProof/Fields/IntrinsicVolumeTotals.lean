module

public import HTProof.Fields.IntrinsicExteriorValue
public import HTProof.Universal.IntrinsicVolumeVertex

/-!
# A total derivative at a vertex does not contribute to the amplitude

Layer F, for statement D8 of `SPEC.md`, section 7. The amplitude of a graph with bulk and defect
vertices is a linear function of polynomials in the derivatives of the letters (`exteriorValue`). A
total derivative at a vertex `v` is the sum of the derivatives of all letters at `v` in one
direction. For a letter which is paired this is plus or minus the derivative in the shift of its
edge. The amplitude of a total derivative times any polynomial is zero (`exteriorValue_total`), by
an integration by parts in the position of `v`. If `v` is on the defect, the direction has to be
along the defect (`Allowed`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open scoped Classical
set_option maxHeartbeats 750000

open MvPolynomial Graph Graph.Defect TensorProduct Marked
variable {n m k h t r s : ℕ}
open Koszul Operator JetWord

variable (D : Finset (Fin n)) (A : Graph n m) (Q : Finset (Fin m)) (ρ : Fin k → Fin n)
  {a : TestForm k (h+r) (t+s)} {L : ℝ} (had : Q ⊆ A.edgeSet D) (hdim : 0 < h+t) (hg : A.Connected) (hm : 0 < m)
  (hd : D.Nonempty) (hc : 0 < r+s) (ha : IsTestData a) (hL : 0 < L)
  (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))

include hg hm hd had hdim hc ha hL hv in
/-- The total derivative at the vertex `v` in the direction `j`, in terms of the derivatives of the
remaining letters and of the shifts of the edges. For one test form its product with any polynomial
`U` has the amplitude zero. -/
theorem edgeValue_total (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D A Q ρ a L ((positionVar ρ m (v,j) +
      ∑ e, (A.lift.incidence e v : ℂ) • shiftVar k (e,j)) * U) = 0 := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [mul_add,map_add,h,h',add_zero]
  | monomial p z =>
    have hu : monomial p (1 : ℂ) = Pairing.edgeSymbol (shiftWord p) (freeWord p) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,mul_smul_comm,map_smul]
    suffices ∀ (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))),
        edgeValue D A Q ρ a L ((positionVar ρ m (v,j) +
          ∑ e, (A.lift.incidence e v : ℂ) • shiftVar k (e,j)) * Pairing.edgeSymbol q l) = 0 by
      rw [this,smul_zero]
    intro q l
    have hp := edgeValue_positions D A Q ρ id hg hm hd had hdim hc ha hL q l [(v,j)]
    simp only [Function.id_comp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hp
    have hs (e : Fin m) : shiftVar k (e,j) * Pairing.edgeSymbol q l = Pairing.edgeSymbol ((e,j)::q) l := by
      simp only [Pairing.edgeSymbol,List.map_cons,List.prod_cons]
      ring
    rw [add_mul,map_add,mul_comm (positionVar _ _ _),hp,
      Graph.Defect.Intrinsic.graphValue_vertex D A Q had q _ hg (ha.partialJet ρ _) v j hv hm hd hdim hc hL,Finset.sum_mul,map_sum]
    simp only [smul_mul_assoc,hs,map_smul,edgeValue_symbol _ _ _ _ _ L ha,smul_eq_mul,
      neg_mul,Finset.sum_neg_distrib,neg_add_cancel]

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (b : Fin k → ι)
  (w : Fin k → Fin (n+1)) (E : Finset (Fin (n+1))) (F : Graph (n+1) m) (S : Finset (Fin m))

include hc hL hdim in
/-- **A total derivative at a vertex times any polynomial has the amplitude zero**, for test fields
and in terms of the derivatives of all letters. The graph is connected and has an edge and a vertex
on the defect. The remaining letters are `b i`, at the vertices `w i`. -/
theorem exteriorValue_total (hk : 0 < k) (hF : F.Connected) (hm : 0 < m) (he : E.Nonempty)
    (hs : S ⊆ F.edgeSet E)
    (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed E h r (v,j))
    (P : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b w E F S L (jetAt (Sum.elim F.src (Sum.elim F.tgt w)) v j * P) = 0 := by
  rw [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,
    differences_jetAt,evaluateEdges_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [edgeValue_total _ _ _ _ hs hdim hF hm he hc (φ.separated_regular b hk i) hL v j hv,zero_smul]


end HTProof.Pairing.Defect.Intrinsic.Transfer
end

module

public import HTProof.Fields.DefectInnerSum
public import HTProof.Universal.DefectShift

/-!
# The amplitude vanishes on total derivatives

Layer F, for the statements F1 and D3 of `SPEC.md` with a defect (section 7). A total derivative of
the word at a vertex gives zero in the sum over the graphs (`amplitude_total`). For a vertex in the
bulk this holds for all holomorphic directions, and for a vertex on the defect for the directions
along the defect. By this property the sum over the graphs can be defined for interactions at the
vertices.

The proof is integration by parts. The derivative in the position of a vertex is the sum of the
derivatives of the letters at this vertex and of the derivatives in the shifts of the edges at this
vertex, with signs. The integral of a graph is zero on this sum (`edgeValue_total`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord

variable (D : Finset (Fin n)) (A : Graph n m) (ρ : Fin k → Fin n)
  {a : TestForm k (h+r) (t+s)} {L : Λ} (hg : A.Connected) (hm : 0 < m)
  (hd : D.Nonempty) (hc : 0 < r+s) (ha : IsTestData a) (hL : 0 < L)
  (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))

include hg hm hd hc ha hL hv in
/-- **Integration by parts at the vertex `v`** in the direction `j`. The integral of a connected
graph with an edge and a vertex on the defect is zero on the product of any polynomial with the
following sum: the derivatives of the letters at `v` plus the derivatives in the shifts of the edges
at `v`, with their signs. If `v` is on the defect, the direction `j` has to be along the defect. -/
theorem edgeValue_total (U : EdgeJets m (Fin k) (h+r)) :
    edgeValue D A ρ a L ((positionVar ρ m (v,j) +
      ∑ e, (A.lift.incidence e v : ℂ) • shiftVar k (e,j)) * U) = 0 := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [mul_add,map_add,h,h',add_zero]
  | monomial p z =>
    have hu : monomial p (1 : ℂ) = edgeSymbol (shiftWord p) (freeWord p) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,mul_smul_comm,map_smul]
    suffices ∀ (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))),
        edgeValue D A ρ a L ((positionVar ρ m (v,j) +
          ∑ e, (A.lift.incidence e v : ℂ) • shiftVar k (e,j)) * edgeSymbol q l) = 0 by
      rw [this,smul_zero]
    intro q l
    have hp := edgeValue_positions D A ρ id hg hm hd hc ha hL q l [(v,j)]
    simp only [Function.id_comp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hp
    have hs (e : Fin m) : shiftVar k (e,j) * edgeSymbol q l = edgeSymbol ((e,j)::q) l := by
      simp only [edgeSymbol,List.map_cons,List.prod_cons]
      ring
    rw [add_mul,map_add,mul_comm (positionVar _ _ _),hp,
      graphIntegral_vertex D A q _ hg hm hd hc (ha.partialJet ρ _) v j hv hL,Finset.sum_mul,map_sum]
    simp only [smul_mul_assoc,hs,map_smul,edgeValue_symbol _ _ _ _ L ha,smul_eq_mul,
      neg_mul,Finset.sum_neg_distrib,neg_add_cancel]

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (b : Fin k → ι)
  (w : Fin k → Fin (n+1)) (E : Finset (Fin (n+1))) (F : Graph (n+1) m)

include hc hL in
/-- The integral of a connected graph with an edge and a vertex on the defect is zero on the product
of any polynomial with the sum of the derivatives of all letters at the vertex `v`, those at the
ends of the edges included. If `v` is on the defect, the direction `j` has to be along the
defect. -/
theorem exteriorValue_total (hk : 0 < k) (hF : F.Connected) (hm : 0 < m) (he : E.Nonempty)
    (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed E h r (v,j))
    (P : Jets (Letter m (Fin k)) (h+r)) :
    exteriorValue φ b w E F L (jetAt (Sum.elim F.src (Sum.elim F.tgt w)) v j * P) = 0 := by
  rw [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,
    differences_jetAt,evaluateEdges_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [edgeValue_total _ _ _ hF hm he hc (φ.separated_regular b hk i) hL v j hv,zero_smul]

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ c : R)

include hc hL in
/-- **The amplitude vanishes on a total derivative** of the word at the vertex `v`, if there are at
least two vertices and one of them is on the defect. For a vertex `v` on the defect the direction
`j` has to be along the defect. -/
theorem amplitude_total (hn : 0 < n) (he : E.Nonempty)
    (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed E h r (v,j)) (P : Jets (Fin k) (h+r)) :
    amplitude G ψ ℏ L E c w b (atInput w v j * P) = 0 := by
  rw [amplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matchingAmplitude_eq]
  split
  · rename_i hp
    have hm : 0 < p.val.card := by
      have ht := edge_bound _ hp.1
      omega
    rw [map_mul,arrange_input,exteriorValue_total hc hL ψ _ _ E _ hp.2 hp.1 hm he v j hv,
      TensorProduct.zero_tmul,smul_zero]
  · rfl

end HTProof.Pairing.Marked
end

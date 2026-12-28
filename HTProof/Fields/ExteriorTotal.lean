module

public import HTProof.Universal.VertexShift
public import HTProof.Fields.ExteriorChain
public import HTProof.Fields.ExteriorEvaluation
public import HTProof.Fields.FreeAmplitude
public import HTProof.Fields.TransportEdges

/-!
# Derivative relations for the exterior evaluation

Layer F, for D3. At a vertex the letters split into free letters,
sources and targets. After edge substitution the free letters give
the position derivative and the paired letters give the incidence
sum of shift derivatives.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {n m H T k : ℕ} (G : Graph n m) (ρ : Fin k → Fin n)

theorem differences_jetAt (v : Fin n) (j : Fin H) :
    differences m (Fin k) H (jetAt (Sum.elim G.src (Sum.elim G.tgt ρ)) v j) =
      positionVar ρ m (v,j) + ∑ e, (G.lift.incidence e v : ℂ) • shiftVar k (e,j) := by
  simp only [jetAt,Fintype.sum_sum_type,differences,
    map_add,map_sum,positionVar,freeVar,shiftVar]
  rw [← add_assoc,add_comm,← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : ρ i = v <;> simp [he]
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hs : G.src e = v <;> by_cases ht : G.tgt e = v <;>
      simp [incidence,Graph.lift,hs,ht]

variable {a : TestForm k H T} {L : ℝ} (hg : G.Connected) (hm : 0 < m)
  (hd : 0 < H+T) (ha : IsTestData a) (hL : 0 < L)

include hg hm hd ha hL in
theorem edgeValue_total (v : Fin n) (j : Fin H) (U : EdgeJets m (Fin k) H) :
    edgeValue G ρ a L ((positionVar ρ m (v,j) +
      ∑ e, (G.lift.incidence e v : ℂ) • shiftVar k (e,j)) * U) = 0 := by
  induction U using MvPolynomial.induction_on' with
  | add P Q h h' => rw [mul_add,map_add,h,h',add_zero]
  | monomial p z =>
    have hu : monomial p (1 : ℂ) = edgeSymbol (shiftWord p) (freeWord p) := by
      rw [← differences_withEdges,← edgeLift_monomial,differences_lift]
    rw [show monomial p z = z • monomial p (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      hu,mul_smul_comm,map_smul]
    suffices ∀ (q : List (Fin m × Fin H)) (u : List (Fin k × Fin H)),
        edgeValue G ρ a L ((positionVar ρ m (v,j) +
          ∑ e, (G.lift.incidence e v : ℂ) • shiftVar k (e,j)) * edgeSymbol q u) = 0 by
      rw [this,smul_zero]
    intro q u
    have hp := edgeValue_positions ρ id G hg hm hd ha hL q u [(v,j)]
    simp only [Function.id_comp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hp
    have hs (e : Fin m) : shiftVar k (e,j) * edgeSymbol q u =
        wordJet (Fin.cons (e,j) q.get) (variablesOf u) := by
      rw [edgeSymbol_eq,wordJet,wordJet,Fin.prod_univ_succ]
      simp only [shiftVar,Fin.cons_zero,Fin.cons_succ]
      ring
    rw [add_mul,map_add,mul_comm (positionVar _ _ _),hp,
      G.WL_vertex hg hm hd (ha.partialJet ρ _) _ hL,Finset.sum_mul,map_sum]
    simp only [smul_mul_assoc,hs,map_smul,edgeValue_wordJet _ _ _ _ ha,smul_eq_mul,
      neg_mul,Finset.sum_neg_distrib,neg_add_cancel]

namespace TestField

variable {ι σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
  {odd : ι → Bool} (φ : TestField odd H T σ J) (b : Fin k → ι)
  (r : Fin k → Fin (n+1)) (F : Graph (n+1) m) (L : ℝ)

theorem exteriorValue_total (hk : 0 < k) (hg : F.Connected) (hm : 0 < m)
    (hd : 0 < H+T) (hL : 0 < L) (v : Fin (n+1)) (j : Fin H)
    (P : Jets (Letter m (Fin k)) H) :
    φ.exteriorValue b r F L (jetAt (Sum.elim F.src (Sum.elim F.tgt r)) v j * P) = 0 := by
  rw [exteriorValue,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,
    differences_jetAt,evaluateEdges_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [edgeValue_total _ _ hg hm hd (φ.separated_regular b hk i) hL,zero_smul]

end TestField
end HTProof.Pairing
end

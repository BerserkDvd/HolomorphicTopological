module

public import HTProof.Fields.DefectLambdaSource
public import HTProof.Fields.IntrinsicLambdaReduce

/-!
# Total derivatives at a vertex of a mixed graph

Layer F, for statement D8 of `SPEC.md`, section 7. `act` is the contraction of the pairs of letters
of a mixed graph, that is, of a connected graph with vertices in the bulk and on the defect, with
the external momenta `μ`. The derivatives of the two letters of a pair become derivatives of the
edge, with opposite signs, and then the edges are contracted (`reduce`).

`act_total`: the sum of the derivatives of all letters at the vertex `v` in the direction `j`, plus
`μ v j`, times any polynomial, is mapped into the ideal of the total derivatives along the defect,
shifted by the sum of the momenta. If `v` is on the defect, this holds for the directions `j` along
the defect. It follows from the relation `symbol_total`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
variable (D : Finset (Fin (n+1))) (G : Graph (n+1) m) (E : Finset (Fin m))
  (hc : 0 < r+s) (hg : G.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (had : E ⊆ G.edgeSet D)
variable (ρ : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))

/-- The contraction of the pairs of letters of the mixed graph `G` with the external momenta `μ`.
The remaining letters are at the vertices `ρ`. -/
def act (t : ℕ) : Jets (Letter m (Fin k)) (h+r) →ₗ[ℂ] Jets (Fin k) (h+r) :=
  (reduce D G E hc hg hd hu had (Defect.Momentum.source ρ μ) t).comp
    (differences m (Fin k) _).toLinearMap

/-- The contraction in terms of the polynomial `shifted`. -/
theorem act_eq (P : Jets (Letter m (Fin k)) (h+r)) :
    act D G E hc hg hd hu had ρ μ t P =
      shifted D hd hu ρ G hg E had hc (differences _ _ _ P) μ t :=
  reduce_eq D G E hc hg hd hu had ρ μ _

variable (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed D h r (v,j))
include hv

/-- The statement of `act_total` for polynomials in the derivatives of the edges and of the
remaining letters. -/
theorem reduce_total (t : ℕ) (U : EdgeJets m (Fin k) (h+r)) :
    reduce D G E hc hg hd hu had (Defect.Momentum.source ρ μ) t
      (((positionVar ρ m (v,j) + MvPolynomial.C (μ v j)) +
        ∑ e, (G.lift.incidence e v : ℂ) • shiftVar k (e,j)) * U) ∈
      ideal k r (Defect.Momentum.tangent μ) := by
  induction U using wordJet_induction with
  | add P Q hp hq => rw [mul_add,map_add]; exact Ideal.add_mem _ hp hq
  | word q P =>
    rw [show wordJet q P = wordJet (List.ofFn q).get P by simp [wordJet,← List.prod_ofFn]]
    generalize List.ofFn q = w
    rw [add_mul,map_add,word_source,reduce_word,Finset.sum_mul,map_sum]
    simp only [smul_mul_assoc,word_shift,reduce_word,map_smul]
    have he := Ideal.mul_mem_left _ P (source_mem ρ μ (symbol_total D G E hc hg hd hu had w t v j hv))
    rw [map_add,map_mul,aeval_X,map_sum,mul_add,Finset.mul_sum,mul_left_comm] at he
    simp only [map_smul,mul_smul_comm] at he
    rw [mul_assoc]
    exact he

/-- **A total derivative at the vertex `v`, shifted by its momentum, is contracted to total
derivatives along the defect,** shifted by the sum of the momenta. -/
theorem act_total (t : ℕ) (P : Jets (Letter m (Fin k)) (h+r)) :
    act D G E hc hg hd hu had ρ μ t
      ((jetAt (Sum.elim G.src (Sum.elim G.tgt ρ)) v j + MvPolynomial.C (μ v j)) * P) ∈
      ideal k r (Defect.Momentum.tangent μ) := by
  rw [act,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,map_add,differences_jetAt,
    show differences m (Fin k) (h+r) (MvPolynomial.C (μ v j)) = MvPolynomial.C (μ v j)
      from AlgHom.commutes _ _,add_right_comm]
  exact reduce_total D G E hc hg hd hu had ρ μ v j hv t _

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

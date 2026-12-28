module

public import HTProof.Fields.DefectLambdaIntegration

/-!
# Substitution of external momenta in mixed symbols

Section 7, F1. The tangent total translates by the sum of the
external tangent momenta. A differentiated edge carries the
incidence sign at its endpoint.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

variable (ρ : Fin k → Fin n) (μ : Fin n → Lambda.Mom (h+r))

theorem source_gen (i : Fin h) :
    aeval (source ρ μ) (gen r (0 : Lambda.Mom h) i) = gen r (tangent μ) i := by
  rw [gen_zero,total,map_sum]
  simp only [aeval_X,source,Finset.sum_add_distrib,gen,tangent,map_sum]
  congr 1
  rw [total]
  unfold jetAt
  rw [Finset.sum_comm]
  simp

theorem source_mem {P : Jets (Fin n) (h+r)} (hp : P ∈ ideal n r (0 : Lambda.Mom h)) :
    aeval (source ρ μ) P ∈ ideal k r (tangent μ) := by
  change P ∈ Submodule.span (Jets (Fin n) (h+r)) (Set.range (gen r (0 : Lambda.Mom h))) at hp
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨a,rfl⟩ := hp
    rw [source_gen]
    exact gen_mem _ _
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add P Q _ _ hp hq => rw [map_add]; exact Ideal.add_mem _ hp hq
  | smul c P _ hp => rw [smul_eq_mul,map_mul]; exact Ideal.mul_mem_left _ _ hp

variable (q : List (Fin m × Fin (h+r))) (P : Jets (Fin k) (h+r))

theorem word_shift (i : Fin m × Fin (h+r)) :
    shiftVar k i * wordJet q.get P = wordJet (i::q).get P := by
  have he (l : List (Fin m × Fin (h+r))) : wordJet l.get P =
      rename (fun a => (Sum.inr a.1,a.2)) P * (l.map (shiftVar k)).prod := by
    conv_rhs => rw [← List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [he,he,List.map_cons,List.prod_cons]
  ring

theorem word_source (v : Fin n) (j : Fin (h+r)) :
    (positionVar ρ m (v,j) + MvPolynomial.C (μ v j)) * wordJet q.get P =
      wordJet q.get (source ρ μ (v,j) * P) := by
  simp only [wordJet,source,map_mul,map_add,rename_C,jetAt,map_sum,positionVar,freeVar]
  simp only [apply_ite (rename _),rename_X,map_zero,mul_assoc]

end HTProof.Pairing.Defect.Momentum
end

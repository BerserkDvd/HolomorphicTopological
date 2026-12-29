module

public import HTProof.Fields.DefectLambdaIntegration

/-!
# Momenta of the inputs in the momentum polynomials

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). In a bracket of inputs with the
momenta `μ v` the momentum of the vertex `v` is replaced by the sum of the derivatives of the
letters at `v` plus `μ v` (`source`). This substitution maps the total momentum of the vertices
along the defect to the total momentum of the letters plus the momentum `tangent μ` of the output.
So it maps the ideal of the total momenta to the ideal shifted by `tangent μ` (`source_mem`). An
identity for momentum polynomials modulo total momenta gives an identity for the brackets with
momenta.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

variable (ρ : Fin k → Fin n) (μ : Fin n → Lambda.Mom (h+r))

/-- The image of the total momentum of the vertices in the direction `i` along the defect is the
total momentum of the letters plus the component of `tangent μ` in this direction. -/
theorem source_gen (i : Fin h) :
    aeval (source ρ μ) (gen r (0 : Lambda.Mom h) i) = gen r (tangent μ) i := by
  rw [gen_zero,total,map_sum]
  simp only [aeval_X,source,Finset.sum_add_distrib,gen,tangent,map_sum]
  congr 1
  rw [total]
  unfold jetAt
  rw [Finset.sum_comm]
  simp

/-- **The substitution maps the ideal of the total momenta to the ideal shifted by the momentum of
the output.** -/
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

/-- The product of a derivative in the shift of an edge with a product of such derivatives and with
`P` is the product for the list with one more derivative. -/
theorem word_shift (i : Fin m × Fin (h+r)) :
    shiftVar k i * wordJet q.get P = wordJet (i::q).get P := by
  have he (l : List (Fin m × Fin (h+r))) : wordJet l.get P =
      rename (fun a => (Sum.inr a.1,a.2)) P * (l.map (shiftVar k)).prod := by
    conv_rhs => rw [← List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [he,he,List.map_cons,List.prod_cons]
  ring

/-- The product of the momentum of the vertex `v` with derivatives in the shifts of the edges and
with `P` is the product of these derivatives with `source ρ μ (v,j) * P`. -/
theorem word_source (v : Fin n) (j : Fin (h+r)) :
    (positionVar ρ m (v,j) + MvPolynomial.C (μ v j)) * wordJet q.get P =
      wordJet q.get (source ρ μ (v,j) * P) := by
  simp only [wordJet,source,map_mul,map_add,rename_C,jetAt,map_sum,positionVar,freeVar]
  simp only [apply_ite (rename _),rename_X,map_zero,mul_assoc]

end HTProof.Pairing.Defect.Momentum
end

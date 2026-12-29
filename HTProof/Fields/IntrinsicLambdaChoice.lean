module

public import HTProof.Fields.IntrinsicLambdaPack

/-!
# The brackets do not depend on the choice of the polynomials

Layer F, for statement D8 of `SPEC.md`, section 7. The weight of a mixed graph, that is, of a
connected graph with vertices in the bulk and on the defect, is a polynomial in the momenta of its
vertices. It is defined by its action on test forms, which determines it only up to the ideal of the
total momentum along the defect.

* `toClass` maps a polynomial in the derivatives of the letters to the class of its local operator
  on the defect, modulo the derivatives `∂_i + ν_i` along the defect.
* `toClass_congr`: two polynomials with the same action on all test forms give the same class, after
  the momenta are replaced by the derivatives of the letters plus the external momenta.
* `shifted_class`: so the class of `shifted` can be computed with any polynomials which have the
  action of the weight.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
variable (odd : ι → Bool) (A : PairingData κ h t) (a : Fin k → ι ⊕ κ) (hk : 0 < k)
  (w : Fin k → Fin (n+1)) (μ : Fin (n+1) → Lambda.Mom (h+r))

/-- The class of the local operator of a polynomial in the derivatives of the letters `a`, modulo
the derivatives `∂_i + ν_i` along the defect. Here `ν` is the sum of the momenta `μ` along the
defect. -/
def toClass : Momenta k h r →ₗ[ℂ] Lambda.Classes (theory odd A r).odd (Defect.Momentum.tangent μ) :=
  (Lambda.opTotals (theory odd A r).odd (Defect.Momentum.tangent μ)).mkQ.comp (packOp odd A a hk r)

/-- **Two polynomials `P` and `Q` in the momenta with the same action on all test forms** give the
same class. `V` is a polynomial in the derivatives of the letters. -/
theorem toClass_congr (P Q : Momenta (n+1) h r)
    (he : ∀ b : Probe (n+1) h t r s, Graph.Defect.action b P = Graph.Defect.action b Q)
    (V : Momenta k h r) :
    toClass odd A a hk μ (V * aeval (Defect.Momentum.source w μ) P) =
      toClass odd A a hk μ (V * aeval (Defect.Momentum.source w μ) Q) := by
  have hz : P - Q ∈ ideal (n+1) r (0 : Lambda.Mom h) :=
    action_kernel (t := t) (s := s) 0 _ (fun b => by rw [map_sub,he b,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub,← mul_sub,← map_sub,toClass,LinearMap.comp_apply,Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (pack_mem odd A a hk _ (Ideal.mul_mem_left _ _ (source_mem w μ hz)))

variable (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
  (B : Graph (n+1) m) (hg : B.Connected)
  (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (hc : 0 < r+s)

/-- The class of the polynomial `shifted` of a mixed graph, for any polynomials `P` which act on the
test forms as the weight of the graph does. -/
theorem shifted_class (Q : EdgeJets m (Fin k) (h+r))
    (P : List (Fin m × Fin (h+r)) → Momenta (n+1) h r)
    (hp : ∀ p ∈ Q.support, ∀ b : Probe (n+1) h t r s,
      Graph.Defect.Intrinsic.localValue D B E (shiftWord p).get b =
        Graph.Defect.action b (P (shiftWord p))) :
    toClass odd A a hk μ (shifted D hm hu w B hg E he hc Q μ t) =
      ∑ p ∈ Q.support, Q.coeff p • toClass odd A a hk μ
        (variablesOf (freeWord p) * aeval (Defect.Momentum.source w μ) (P (shiftWord p))) := by
  rw [shifted,map_sum]
  refine Finset.sum_congr rfl fun p hq => ?_
  rw [map_smul]
  exact congrArg (Q.coeff p • ·) (toClass_congr (s := s) odd A a hk w μ _ _ (fun b =>
    (Graph.Defect.Intrinsic.local_polynomial D B E _ hg hm hu he hc b).symm.trans (hp p hq b)) _)

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

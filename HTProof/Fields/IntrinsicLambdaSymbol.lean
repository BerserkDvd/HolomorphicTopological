module

public import HTProof.Fields.IntrinsicEta
public import HTProof.Fields.DefectLambdaTerms

/-!
# External momenta for a mixed collision with intrinsic fields

Section 7, F2. The shift acts on the universal momentum polynomial.
The external normal components at marked vertices are irrelevant.
Surviving intrinsic letters still have no normal jets.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}

variable (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty)
  (w : Fin k → Fin (n+1)) (B : Graph (n+1) m) (hg : B.Connected)
  (E : Finset (Fin m)) (he : E ⊆ B.edgeSet D) (hc : 0 < r+s)
  (Q : EdgeJets m (Fin k) (h+r)) (μ : Fin (n+1) → Lambda.Mom (h+r))

def shifted (t : ℕ) : Momenta k h r :=
  ∑ p ∈ Q.support, Q.coeff p • (variablesOf (freeWord p) *
    aeval (Defect.Momentum.source w μ) (Graph.Defect.Intrinsic.mixedPoly D B E (shiftWord p).get t hg hm hu he hc))

theorem shifted_zero :
    shifted D hm hu w B hg E he hc Q 0 t = outputSymbol D hm hu w B hg E he hc t Q := by
  have hz : Defect.Momentum.source w (0 : Fin (n+1) → Lambda.Mom (h+r)) =
      fun i => jetAt w i.1 i.2 := by funext i; simp [Defect.Momentum.source]
  rw [shifted,hz]
  rfl

theorem shifted_agrees (ν : Fin (n+1) → Lambda.Mom (h+r))
    (hν : ∀ i, Allowed D h r i → μ i.1 i.2 = ν i.1 i.2) :
    shifted D hm hu w B hg E he hc Q μ t = shifted D hm hu w B hg E he hc Q ν t := by
  have hs (P : Momenta (n+1) h r) (hp : P ∈ allowedSpan D h r) :
      aeval (Defect.Momentum.source w μ) P = aeval (Defect.Momentum.source w ν) P := by
    induction hp using Submodule.span_induction with
    | mem P hp =>
      obtain ⟨u,hu,rfl⟩ := hp
      simp only [variablesOf,map_list_prod,List.map_map,Function.comp_def,aeval_X]
      exact congrArg List.prod (List.map_congr_left fun i hi => by rw [Defect.Momentum.source,Defect.Momentum.source,hν i (hu i hi)])
    | zero => rw [map_zero,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul c x _ hx => rw [map_smul,map_smul,hx]
  unfold shifted
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hs _ (Graph.Defect.Intrinsic.poly_allowed D B E _ hg hm hu he hc)]

variable (odd : ι → Bool) (A : PairingData κ h t) (a : Fin k → ι ⊕ κ) (hk : 0 < k)

def packOp (r : ℕ) : Momenta k h r →ₗ[ℂ] Op (theory odd A r).odd h :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    let v := packed a hk d
    if ∀ i, asJet (project (v.label i)) = v.label i then
      (vertexFactor h)⁻¹ • remove (theory odd A r).odd h
        (((theory odd A r).fields.letters (project ∘ v.label)).realize (tensorJets v.jet))
    else 0

theorem pack_class (P : Momenta k h r) :
    (totalsOp (theory odd A r).odd h).mkQ (packOp odd A a hk r P) = realize A a hk odd P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,realize_monomial]
    have he' : packOp odd A a hk r (monomial d 1) =
        let v := packed a hk d
        if ∀ i, asJet (project (v.label i)) = v.label i then
          (vertexFactor h)⁻¹ • remove (theory odd A r).odd h
            (((theory odd A r).fields.letters (project ∘ v.label)).realize (tensorJets v.jet))
        else 0 := Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    rw [he',projectWord]
    dsimp only
    split
    · rw [map_smul]
      rfl
    · simp only [map_zero,smul_zero]

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

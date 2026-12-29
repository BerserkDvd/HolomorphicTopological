module

public import HTProof.Fields.IntrinsicEta
public import HTProof.Fields.DefectLambdaTerms

/-!
# The polynomial of a mixed graph with external momenta

Layer F, for statement D8 of `SPEC.md`, section 7. In the `λ`-brackets every input has a momentum.
Let `B` be a connected graph with vertices in the bulk and on the defect, and let the vertex `v`
have the momentum `μ v`. The momentum `λ_v` in the weight of the graph acts as the sum of the
derivatives of the remaining letters at `v`, plus `μ v`.

* `shifted` is the polynomial in the derivatives of the remaining letters which this gives.
* `shifted_zero`: for `μ = 0` it is the polynomial `outputSymbol` of the vector field.
* `shifted_agrees`: at a vertex on the defect only the components of `μ v` along the defect matter.
* `packOp` turns a polynomial in the derivatives of given letters into a local operator on the
  defect, without its constant term. `pack_class`: the interaction of this operator is `realize`.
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

/-- **The polynomial of the mixed graph `B` with the momenta `μ`.** In `Q` the derivatives of the
edges are replaced by the weight of `B` for these derivatives. The momentum of a vertex in the
weight is the sum of the derivatives of the remaining letters at this vertex plus its external
momentum. `w` gives the vertices of the remaining letters. -/
def shifted (t : ℕ) : Momenta k h r :=
  ∑ p ∈ Q.support, Q.coeff p • (variablesOf (freeWord p) *
    aeval (Defect.Momentum.source w μ) (Graph.Defect.Intrinsic.mixedPoly D B E (shiftWord p).get t hg hm hu he hc))

/-- Without external momenta it is the polynomial in the vector field on the defect. -/
theorem shifted_zero :
    shifted D hm hu w B hg E he hc Q 0 t = outputSymbol D hm hu w B hg E he hc t Q := by
  have hz : Defect.Momentum.source w (0 : Fin (n+1) → Lambda.Mom (h+r)) =
      fun i => jetAt w i.1 i.2 := by funext i; simp [Defect.Momentum.source]
  rw [shifted,hz]
  rfl

/-- The polynomial does not depend on the components normal to the defect of the momenta of the
vertices on the defect. -/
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

/-- The local operator on the defect, without its constant term, which is given by a polynomial in
the derivatives of the letters `a`. A monomial in which a field of the defect has a normal
derivative is mapped to zero. As in `realize`, the factor `vertexFactor h = π^(-h)` of the integral
over the defect is divided out. -/
def packOp (r : ℕ) : Momenta k h r →ₗ[ℂ] Op (theory odd A r).odd h :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    let v := packed a hk d
    if ∀ i, asJet (project (v.label i)) = v.label i then
      (vertexFactor h)⁻¹ • remove (theory odd A r).odd h
        (((theory odd A r).fields.letters (project ∘ v.label)).realize (tensorJets v.jet))
    else 0

/-- The interaction of the local operator `packOp` is `realize`. -/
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

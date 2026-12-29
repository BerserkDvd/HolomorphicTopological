module

public import HTProof.Fields.IntrinsicLambdaSymbol

/-!
# The `λ`-brackets of words in the bulk and on the defect

Layer F, for statement D8 of `SPEC.md`, section 7. The words `x` are at the vertices of graphs with
vertices in the bulk and on the defect, and `D` is the set of the vertices on the defect. The word
at the vertex `v` has the momentum `μ v` and the coefficient `c v`.

* `piece` is the contribution of a matching of the letters, and `representative` the sum over all
  matchings. These are local operators on the defect without constant term, with coefficients in
  `R`.
* `bracket` is the class of this sum modulo the derivatives `∂_i + ν_i` along the defect. Here `ν`
  is the sum of all momenta, restricted to the directions of the defect (`Defect.Momentum.tangent`).
  Constant terms are not part of the bracket.
* `depends_on_allowed`: at a vertex on the defect only the momentum along the defect matters.
* `zero`: for momenta zero the interaction of the bracket is the sum of the terms `etaTerm` of the
  vector field on the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
open Koszul
variable [Ring R] [Algebra ℂ R]
  (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (ω : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)
  (μ : Fin (n+1) → Lambda.Mom (h+r))

/-- The contribution of the matching `p` to the bracket, as a local operator on the defect. It is
zero unless the graph is connected and some letter remains. It contains the orientation `ω`, the
Wick factor, the power of the loop parameter and the coefficients of the words. -/
def piece (p : Matching (JetWord.owner x)) : Op (theory G.odd A r).odd h ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let y := JetWord.labels x
    let C := colors D (JetWord.owner x) y p
    (ω D (graph p) C * wickFactor (oddPlaces (Sum.elim G.odd A.odd) y)
      (pair G A D (JetWord.owner x) y) p) •
      (packOp G.odd A (y ∘ freeLabel p) hp.2 r
        (shifted D hm hu (freeOwner p) (graph p) hp.1 C (allowed D _ y p) hc
          (differences _ _ _ (arrange p (tensorJets (jets x)))) μ t) ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ))
  else 0

/-- The sum of the contributions of all matchings, as a local operator on the defect. -/
def representative : Op (theory G.odd A r).odd h ⊗[ℂ] R :=
  ∑ p, piece D hm hu hc G A ω ℏ x u c μ p

/-- **The bracket of the words `x` at the momenta `μ`**: the class of `representative` modulo the
derivatives `∂_i + ν_i` along the defect, for the sum `ν` of the momenta along the defect. -/
def bracket : Lambda.Classes (theory G.odd A r).odd (Defect.Momentum.tangent μ) ⊗[ℂ] R :=
  (Lambda.opTotals (theory G.odd A r).odd (Defect.Momentum.tangent μ)).mkQ.rTensor R
    (representative D hm hu hc G A ω ℏ x u c μ)

/-- The sum over the matchings does not depend on the components normal to the defect of the momenta
at the vertices on the defect. -/
theorem depends_on_allowed (ν : Fin (n+1) → Lambda.Mom (h+r))
    (hν : ∀ i, Allowed D h r i → μ i.1 i.2 = ν i.1 i.2) :
    representative D hm hu hc G A ω ℏ x u c μ = representative D hm hu hc G A ω ℏ x u c ν := by
  simp only [representative,piece,shifted_agrees D hm hu _ _ _ _ _ hc _ μ ν hν]

/-- For momenta zero the interaction of the sum over the matchings is the sum of the terms of the
vector field. -/
theorem representative_zero :
    (totalsOp (theory G.odd A r).odd h).mkQ.rTensor R
      (representative D hm hu hc G A ω ℏ x u c 0) =
      ∑ p, etaTerm D hm hu hc G A ω ℏ x u c p := by
  rw [representative,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold piece etaTerm
  split
  · dsimp only
    rw [map_smul,LinearMap.rTensor_tmul,pack_class,shifted_zero]
  · rw [map_zero]

/-- The map from the classes at momenta zero to the interactions on the defect. It is induced by the
identity on the local operators. -/
def atZero (odd : ι → Bool) (A : PairingData κ h t) (n r : ℕ) :
    Lambda.Classes (theory odd A r).odd (Defect.Momentum.tangent (h := h) (r := r)
      (0 : Fin n → Lambda.Mom (h+r))) →ₗ[ℂ] Local odd A r :=
  (Lambda.opTotals (theory odd A r).odd (Defect.Momentum.tangent (h := h) (r := r)
      (0 : Fin n → Lambda.Mom (h+r)))).mapQ (totalsOp (theory odd A r).odd h) LinearMap.id (by
    rw [show Defect.Momentum.tangent (h := h) (r := r) (0 : Fin n → Lambda.Mom (h+r)) = 0 by
      funext i; simp [Defect.Momentum.tangent],Lambda.opTotals_zero]
    exact le_rfl)

/-- **For momenta zero the bracket is the sum of the terms `etaTerm`** of the vector field on the
defect. -/
theorem zero :
    (atZero G.odd A (n+1) r).rTensor R (bracket D hm hu hc G A ω ℏ x u c 0) =
      ∑ p, etaTerm D hm hu hc G A ω ℏ x u c p := by
  rw [bracket,← LinearMap.comp_apply,← LinearMap.rTensor_comp]
  exact representative_zero D hm hu hc G A ω ℏ x u c

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

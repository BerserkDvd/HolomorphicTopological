module

public import HTProof.Fields.IntrinsicLambdaSymbol

/-!
# Mixed lambda brackets on words

Section 7, F2. Sum connected coloured matchings. The output
is taken modulo constants and the shifted tangential total
derivatives. So central terms are not part of the bracket.
At zero momentum the ordinary defect quotient recovers the
mixed vector, with the identical orientation and loop factors.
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

def representative : Op (theory G.odd A r).odd h ⊗[ℂ] R :=
  ∑ p, piece D hm hu hc G A ω ℏ x u c μ p

def bracket : Lambda.Classes (theory G.odd A r).odd (Defect.Momentum.tangent μ) ⊗[ℂ] R :=
  (Lambda.opTotals (theory G.odd A r).odd (Defect.Momentum.tangent μ)).mkQ.rTensor R
    (representative D hm hu hc G A ω ℏ x u c μ)

theorem depends_on_allowed (ν : Fin (n+1) → Lambda.Mom (h+r))
    (hν : ∀ i, Allowed D h r i → μ i.1 i.2 = ν i.1 i.2) :
    representative D hm hu hc G A ω ℏ x u c μ = representative D hm hu hc G A ω ℏ x u c ν := by
  simp only [representative,piece,shifted_agrees D hm hu _ _ _ _ _ hc _ μ ν hν]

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

def atZero (odd : ι → Bool) (A : PairingData κ h t) (n r : ℕ) :
    Lambda.Classes (theory odd A r).odd (Defect.Momentum.tangent (h := h) (r := r)
      (0 : Fin n → Lambda.Mom (h+r))) →ₗ[ℂ] Local odd A r :=
  (Lambda.opTotals (theory odd A r).odd (Defect.Momentum.tangent (h := h) (r := r)
      (0 : Fin n → Lambda.Mom (h+r)))).mapQ (totalsOp (theory odd A r).odd h) LinearMap.id (by
    rw [show Defect.Momentum.tangent (h := h) (r := r) (0 : Fin n → Lambda.Mom (h+r)) = 0 by
      funext i; simp [Defect.Momentum.tangent],Lambda.opTotals_zero]
    exact le_rfl)

theorem zero :
    (atZero G.odd A (n+1) r).rTensor R (bracket D hm hu hc G A ω ℏ x u c 0) =
      ∑ p, etaTerm D hm hu hc G A ω ℏ x u c p := by
  rw [bracket,← LinearMap.comp_apply,← LinearMap.rTensor_comp]
  exact representative_zero D hm hu hc G A ω ℏ x u c

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

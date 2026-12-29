module

public import HTProof.Fields.IntrinsicLambdaChoice
public import HTProof.Fields.IntrinsicLambdaTotal

/-!
# Total derivatives of the inputs of the mixed brackets

Layer F, for statement D8 of `SPEC.md`, section 7: this is statement F2 for the graphs with vertices
in the bulk and on the defect.

* `contribution` is the contribution of a matching to the bracket, as a linear map of the polynomial
  in the derivatives of all letters, and `wick` is the sum over all matchings. `wick_word`: for
  given words it is the bracket of `IntrinsicLambdaWord.lean`.
* `shifted_total`: it is zero on a total derivative at a vertex `v` which is shifted by the momentum
  of `v`. If `v` is on the defect, this holds for the directions along the defect.
* `input_derivative`: so a total derivative in the direction `j` of the input at `v` acts as the
  multiplication by `-μ v j`. For momenta zero it gives zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
namespace Momentum
open Operator JetWord Graph Graph.Defect TensorProduct MvPolynomial Defect.Momentum
variable {ι κ R : Type} {n m k h t r s : ℕ}
open Koszul
variable [Ring R] [Algebra ℂ R] {l : ℕ}
  (D : Finset (Fin (n+1))) (hm : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (ω : Orientation) (ℏ b : R) (μ : Fin (n+1) → Lambda.Mom (h+r))
  (a : Fin l → ι ⊕ κ)

/-- The contribution of the matching `p` to the bracket at the momenta `μ`, as a linear map of the
polynomial in the derivatives of the letters `a`. `b` is the product of the coefficients of the
words. The contribution is zero unless the graph is connected and some letter remains. -/
def contribution {w : Fin l → Fin (n+1)} (p : Matching w) :
    Jets (Fin l) (h+r) →ₗ[ℂ]
      Lambda.Classes (theory G.odd A r).odd (Defect.Momentum.tangent μ) ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    let C := colors D w a p
    (ω D (graph p) C * wickFactor (oddPlaces (Sum.elim G.odd A.odd) a)
      (pair G A D w a) p) •
      (TensorProduct.mk ℂ _ R |>.flip (ℏ ^ loops (n+1) p.val.card * b)).comp
        ((toClass G.odd A (a ∘ freeLabel p) hp.2 μ).comp
          ((act D (graph p) C hc hp.1 hm hu (allowed D w a p) (freeOwner p) μ t).comp
            (arrange p).toLinearMap))
  else 0

/-- The sum of the contributions of all matchings of the letters `a` at the vertices `w`. -/
def wick (w : Fin l → Fin (n+1)) :
    Jets (Fin l) (h+r) →ₗ[ℂ]
      Lambda.Classes (theory G.odd A r).odd (Defect.Momentum.tangent μ) ⊗[ℂ] R :=
  ∑ p : Matching w, contribution D hm hu hc G A ω ℏ b μ a p

/-- For the words `x` with the coefficients `c` the sum over the matchings is the bracket. -/
theorem wick_word (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r)) (u : Fin (n+1) → ℕ)
    (c : Fin (n+1) → R) :
    wick D hm hu hc G A ω ℏ (collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ)
      μ (JetWord.labels x) (JetWord.owner x) (tensorJets (jets x)) =
      bracket D hm hu hc G A ω ℏ x u c μ := by
  rw [wick,LinearMap.sum_apply,bracket,representative,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold contribution piece
  split
  · dsimp only
    rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,AlgHom.toLinearMap_apply,act_eq,map_smul,LinearMap.rTensor_tmul]
    rfl
  · rw [LinearMap.zero_apply,map_zero]

variable (w : Fin l → Fin (n+1)) (v : Fin (n+1)) (j : Fin (h+r))
  (hv : Allowed D h r (v,j))
include hv

/-- The sum over the matchings is zero on the total derivative at the vertex `v` in the direction
`j`, shifted by the momentum `μ v j`. -/
theorem shifted_total (P : Jets (Fin l) (h+r)) :
    wick D hm hu hc G A ω ℏ b μ a w ((atInput w v j + MvPolynomial.C (μ v j)) * P) = 0 := by
  rw [wick,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold contribution
  split
  · rename_i hp
    dsimp only
    rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,map_mul (arrange p),map_add (arrange p),arrange_input,
      show arrange p (MvPolynomial.C (μ v j)) = MvPolynomial.C (μ v j) from AlgHom.commutes _ _,
      toClass,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (pack_mem G.odd A _ hp.2 _
        (act_total D _ _ hc hp.1 hm hu (allowed D w a p) _ μ v j hv t _)),map_zero,smul_zero]
  · exact LinearMap.zero_apply _

/-- **A total derivative of the input at the vertex `v`** acts as the multiplication by `-μ v j`. If
`v` is on the defect, `j` has to be a direction along the defect. -/
theorem input_derivative (P : Jets (Fin l) (h+r)) :
    wick D hm hu hc G A ω ℏ b μ a w (atInput w v j * P) =
      -(μ v j • wick D hm hu hc G A ω ℏ b μ a w P) := by
  have hz := shifted_total D hm hu hc G A ω ℏ b μ a w v j hv P
  rw [add_mul,← MvPolynomial.smul_eq_C_mul,map_add,map_smul] at hz
  exact eq_neg_of_add_eq_zero_left hz

end Momentum
end HTProof.Pairing.Defect.Intrinsic
end

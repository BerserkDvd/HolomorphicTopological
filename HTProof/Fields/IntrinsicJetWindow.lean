module

public import HTProof.Fields.IntrinsicInputKernel

/-!
# The sum over the matchings in the vector field as a function of the letters

Layer F, for statement D8 of `SPEC.md`, section 7. The words at the vertices are given by their
letters and a polynomial in the derivatives of these.

* `symbol` is the sum over the matchings in the mixed part `mixedEta` of the vector field, as a
  linear map from the polynomials in the derivatives to the interactions on the defect with
  coefficients in `R`. All coefficients of the words are one.
* `symbol_total`: it is zero on total derivatives at a vertex. If the vertex is on the defect, this
  holds for the directions along the defect. So `symbol` is a `JetKernel` (`letters`), and the
  statements of `IntrinsicInputSlots.lean` can be applied.
* `Adjacent` is the condition that it is multiplied by the Koszul sign if two neighbouring letters at
  the same vertex are exchanged. It follows from `GraphExchange` in `IntrinsicLambdaExchange.lean`,
  which is a condition on the weights of the graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.WordSum
open scoped Classical
open Operator JetWord Graph Graph.Defect Koszul TensorProduct Lambda
set_option maxHeartbeats 800000
variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {n m k l h t r s : ℕ}
  (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (χ : Orientation)
  (hc : 0 < r+s) (ℏ : R) (D : Finset (Fin (n+1)))

/-- The sum over the matchings of the letters `a` at the vertices `w`, at momenta zero, as a linear
map of the polynomial in their derivatives. It is zero unless there are vertices in the bulk and on
the defect. -/
def symbol (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Local G.odd A r ⊗[ℂ] R :=
  if hd : D.Nonempty ∧ Dᶜ.Nonempty then
    ((Momentum.atZero G.odd A (n+1) r).rTensor R).comp
      (Momentum.wick D hd.1 hd.2 hc G A χ ℏ 1 0 a w)
  else 0

/-- The sum is zero on a total derivative at the vertex `v` in the direction `j`. If `v` is on the
defect, `j` has to be a direction along the defect. -/
theorem symbol_total (w : Fin l → Fin (n+1)) (a : Fin l → ι ⊕ κ)
    (v : Fin (n+1)) (j : Fin (h+r)) (hv : Allowed D h r (v,j)) (U : Jets (Fin l) (h+r)) :
    symbol G A χ hc ℏ D w a (atInput w v j * U) = 0 := by
  rw [symbol]
  split
  · rename_i hd
    rw [LinearMap.comp_apply,Momentum.input_derivative _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv]
    simp
  · rfl

/-- The sum over the matchings as a function of the letters which is zero on total derivatives. -/
def letters (n : ℕ) : JetKernel G A n (Local G.odd A r ⊗[ℂ] R) where
  symbol D := symbol G A χ hc ℏ D
  total_zero D := symbol_total G A χ hc ℏ D

/-- **The condition for exchanging letters**: for the graphs with `n+1` vertices the sum over the
matchings is multiplied by the Koszul sign if two neighbouring letters at the same vertex are
exchanged. It holds if the weights of the graphs satisfy `GraphExchange` in
`IntrinsicLambdaExchange.lean`. -/
def Adjacent (n : ℕ) : Prop := (letters G A χ hc ℏ n).Exchanges

end HTProof.Pairing.Defect.Intrinsic.WordSum
end

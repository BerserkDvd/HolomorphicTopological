module

public import HTProof.Fields.IntrinsicWickExistence
public import HTProof.Universal.IntrinsicWeightWhole

/-!
# The equation for the coupling on a defect, with the integrals as weights

Layer F, for statement D8 of `SPEC.md`, section 7. The equation for the coupling on the defect
contains a sum over the tight graphs with bulk and defect vertices (`mixedEta`). In
`IntrinsicEta.lean` the weight of a graph is a polynomial that is only known to exist, by the limit
of the boundary terms at small scales. Here the weights are the convergent integrals of statement
U6, and the sum is the formula of `SPEC.md` (`mixedEta_eq_weight`):

  `mixedEta B Y χ = ∑_n 1/n! ∑_e ∑_p ħ^(b₁(Γ)) χ(Γ) σ(Γ) ⟨p⟩ I_Γ(∂; z) ▷ (O_1, …, O_n)_p`.

* `e` runs over the tuples of `n` terms of the presentations `B` of the bulk coupling and `Y` of the
  coupling on the defect. The terms of `Y` are at the defect vertices of the graph.
* `p` runs over the matchings of letters of different vertices for which the graph `Γ` is connected,
  has both kinds of vertices, is tight and leaves a letter (`weightTerm`).
* `⟨p⟩` is the Wick factor: the product of the pairings of the letters and the sign which moves the
  pairs to the front. The coefficients of the terms are collected to the right.
* `σ(Γ)` is `wholeSign`, the sign of the volume form of the defect; `χ(Γ)` is any number attached to
  each graph, for example a sign (`Orientation`).
* `I_Γ(∂; z) ▷` is `contraction`: the derivatives of the paired letters become derivatives in the
  shifts of the edges, and the momentum of a vertex acts as the sum of the derivatives of its
  remaining letters. The polynomial `relativePoly` has the values `relativeWeight`, the integrals of
  the plane waves (`eval_relativePoly` in `Universal/IntrinsicWeightValues.lean`).
* `letterOperator` turns the result into an interaction on the defect. No power of `π` is left.

`defectEta_eq_weight` is the vector field of D8 on a defect of dimension `p > 0`: the eta function
of the theory on the defect, with the loop parameter multiplied by `loopSign p`, plus `(-1)^p` times
this sum, with the sign `χ'(Γ)` of `SPEC.md`, which is `mixedMaster`. The sum runs over all orders
of the vertices, with the factor `1/n!`. In `SPEC.md` the bulk vertices come first, with the factor
`1/(a! b!)`. This is the same sum (`IntrinsicWeightOrdered.lean`).

The proof compares the integrals of both sides over all test fields. By `sum_eq_zero_iff` these
determine an interaction, that is, a local operator modulo total derivatives and constants.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator JetWord Koszul Graph TensorProduct
open Operator.PairingData (loopSign)
open Graph.Defect.Intrinsic (integralPoly relativePoly wholeSign)
open scoped Classical

variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}

section Operator

variable (A : PairingData κ h t) (x : Fin k → ι ⊕ κ) (hk : 0 < k) (odd : ι → Bool)

/-- **A polynomial in the derivatives of the letters `x` as an interaction on the defect.** A
monomial gives the class of the product of the letters with these derivatives, restricted to the
defect; it is zero if a field of the defect has a normal derivative. -/
def letterOperator : Graph.Defect.Momenta k h r →ₗ[ℂ] Local odd A r :=
  Graph.Defect.vertexFactor h • realize A x hk odd

/-- The interaction of a monomial is the class of the product of the letters with its derivatives,
without a power of `π`. -/
theorem letterOperator_monomial (d : Fin k × Fin (h+r) →₀ ℕ) :
    letterOperator A x hk odd (MvPolynomial.monomial d 1) = projectWord A (packed x hk d) odd := by
  rw [letterOperator, LinearMap.smul_apply, realize_monomial, smul_smul,
    mul_inv_cancel₀ (Graph.Defect.vertexFactor_ne h), one_smul]

end Operator

/-- **The contraction `I_Γ(∂; z) ▷ Q`.** Here `Q` is a polynomial in the shifts of the edges and in
the derivatives of the remaining letters. The shifts in a monomial of `Q` give the derivatives of
`I_Γ(λ; z)` at `z = 0`. The momentum `λ_v` acts as the sum of the derivatives of the remaining
letters at `v`; the letter `i` belongs to the vertex `w i`. -/
def contraction (D : Finset (Fin (n+1))) (w : Fin k → Fin (n+1)) (Γ : Graph (n+1) m) (t s : ℕ)
    (Q : EdgeJets m (Fin k) (h+r)) : Graph.Defect.Momenta k h r :=
  ∑ p ∈ Q.support, Q.coeff p • (variablesOf (freeWord p) *
    substitute w _ (relativePoly D Γ (shiftWord p).get t s))

variable {R : Type} [Ring R] [Algebra ℂ R]

section Term

variable (D : Finset (Fin (n+1))) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- **The contribution of a matching** `p` of the letters of the operators `x` to the vector field.
The vertices in `D` are on the defect and the others in the bulk; `C` is the set of the edges with
the propagator of the defect. The numbers `u` are the parities of the coefficients `c`. -/
def weightTerm (p : Matching (JetWord.owner x)) : Local G.odd A r ⊗[ℂ] R :=
  let y := JetWord.labels x
  let Γ := graph p
  let C := colors D (JetWord.owner x) y p
  if hp : Γ.Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D Γ C h t r s then
    (χ D Γ C * wholeSign D h t r s *
      wickFactor (oddPlaces (Sum.elim G.odd A.odd) y) (pair G A D (JetWord.owner x) y) p) •
      (letterOperator A (y ∘ freeLabel p) hp.2.1 G.odd
        (contraction D (freeOwner p) Γ t s
          (differences _ _ _ (arrange p (tensorJets (jets x))))) ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card * collect (degree (Sum.elim G.odd A.odd) ∘ x) u c Finset.univ))
  else 0

end Term

section Integral

variable [Fintype σ] [Fintype J] (D : Finset (Fin (n+1))) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
  (hc : 0 < r+s) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

section Symbol

variable (w : Fin k → Fin (n+1)) (Γ : Graph (n+1) m) (hg : Γ.Connected) (E : Finset (Fin m))
  (he : E ⊆ Γ.edgeSet D) (a : Fin k → ι ⊕ κ) (hk : 0 < k)

/-- The polynomials `mixedPoly` and `integralPoly` give interactions with the same value on all test
fields. The first one is defined by the limit of the boundary terms at small scales, the second one
by the integral `I_Γ`. -/
theorem integral_edgeSymbol (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    integral G.odd A φ ψ (realize A a hk G.odd (edgeSymbol D hd hu w Γ hg E he hc t q l)) =
      integral G.odd A φ ψ (realize A a hk G.odd
        (variablesOf l * substitute w _ (integralPoly D Γ E q.get t s))) := by
  rw [integral_realize, integral_realize]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  rw [edgeSymbol, ← action_substitute, ← action_substitute]
  exact Graph.Defect.Intrinsic.action_mixedPoly hg hd hu he hc _ _

/-- The interaction with the polynomial `outputSymbol` has on all test fields the value of the
contraction with the integral `I_Γ`, times the sign `σ(Γ)`, if the graph is tight, and zero if
not. -/
theorem integral_outputSymbol (Q : EdgeJets m (Fin k) (h+r)) :
    integral G.odd A φ ψ (realize A a hk G.odd (outputSymbol D hd hu w Γ hg E he hc t Q)) =
      if Graph.Defect.Intrinsic.Laman D Γ E h t r s then
        wholeSign D h t r s • integral G.odd A φ ψ (letterOperator A a hk G.odd
          (contraction D w Γ t s Q))
      else 0 := by
  simp only [outputSymbol, map_sum, map_smul, integral_edgeSymbol D hd hu hc G A φ ψ]
  split
  · rename_i hl
    simp only [contraction, letterOperator, map_sum, map_smul, LinearMap.smul_apply,
      Finset.smul_sum, Graph.Defect.Intrinsic.integralPoly_eq hl, mul_smul_comm, smul_smul]
    exact Finset.sum_congr rfl fun p _ => congrArg (· • _) (by ring)
  · rename_i hl
    simp only [Graph.Defect.Intrinsic.integralPoly_zero _ hl, map_zero, mul_zero, smul_zero,
      Finset.sum_const_zero]

end Symbol

variable (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord (ι ⊕ κ) (h+r))
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R)

/-- On all test fields the two forms of the contribution of a matching agree. -/
theorem integral_etaTerm (p : Matching (JetWord.owner x)) :
    (integral G.odd A φ ψ).rTensor R (etaTerm D hd hu hc G A χ ℏ x u c p) =
      (integral G.odd A φ ψ).rTensor R (weightTerm D G A χ ℏ x u c p) := by
  unfold etaTerm weightTerm
  dsimp only
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [dite_eq_right hp, dite_eq_right fun hh => hp ⟨hh.1, hh.2.1⟩]
  rw [dite_eq_left hp, map_smul, LinearMap.rTensor_tmul, integral_outputSymbol D hd hu hc G A φ ψ]
  by_cases hl : Graph.Defect.Intrinsic.Laman D (graph p)
      (colors D (JetWord.owner x) (JetWord.labels x) p) h t r s
  · rw [ite_eq_left hl, dite_eq_left ⟨hp.1, hp.2, hd, hu, hl⟩, map_smul, LinearMap.rTensor_tmul,
      ← TensorProduct.smul_tmul', smul_smul]
    exact congrArg (· • _) (by ring)
  · rw [ite_eq_right hl, dite_eq_right fun hh => hl hh.2.2.2.2, zero_tmul, smul_zero, map_zero]

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
/-- **The contribution of a matching with the integral `I_Γ` as the weight.** -/
theorem etaTerm_eq_weight (p : Matching (JetWord.owner x)) :
    etaTerm D hd hu hc G A χ ℏ x u c p = weightTerm D G A χ ℏ x u c p := by
  rw [← sub_eq_zero]
  refine ((sum_eq_zero_iff G A hc (0 : In G.odd (h+r) ⊗[ℂ] R) _).mp fun φ ψ => ?_).2
  rw [map_zero, zero_add, map_sub, sub_eq_zero]
  exact integral_etaTerm D hd hu hc G A φ ψ χ ℏ x u c p

end Integral

section Coupling

variable {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (χ : Orientation) (hc : 0 < r+s)

/-- **The mixed part of the vector field with the integrals `I_Γ` as weights**: the sum over the
tuples `e` of `n = k+2` terms of the two couplings and over the matchings of their letters, with the
factor `1/n!`. It is finite because the coefficients are nilpotent. -/
def weightEta : Local G.odd A r ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, ∑ p,
      weightTerm (marked e) G A χ P.hbar
        (Sum.elim (bulkWord κ ∘ B.word) (defectWord ∘ Y.word) ∘ e)
        (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p

/-- The term of a tuple with the integrals `I_Γ` as weights. -/
theorem etaTuple_eq_weight (hc : 0 < r+s) (χ : Orientation) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    etaTuple B Y χ hc e = ∑ p, weightTerm (marked e) G A χ P.hbar (words B Y e) (parities B Y e)
      (coefficients B Y e) p := by
  unfold etaTuple
  split
  · exact Finset.sum_congr rfl fun p _ => etaTerm_eq_weight ..
  · rename_i hd
    exact (Finset.sum_eq_zero fun p _ => dite_eq_right fun hh => hd ⟨hh.2.2.1, hh.2.2.2.1⟩).symm

/-- **The mixed part of the vector field on the coupling of the defect is the sum over the tight
graphs with the convergent integrals `I_Γ` as weights.** -/
theorem mixedEta_eq_weight : mixedEta B Y χ hc = weightEta B Y χ :=
  Finset.sum_congr rfl fun _ _ => congrArg (_ • ·)
    (Finset.sum_congr rfl fun e _ => etaTuple_eq_weight B Y hc χ e)

/-- **The vector field of statement D8 on the coupling of the defect**, for any presentations of the
two couplings: the eta function of the theory on the defect, and `(-1)^p` times the sum over the
tight graphs with both kinds of vertices, with the sign `χ'(Γ) σ(Γ)` and the weight `I_Γ`. -/
theorem defectEta_eq_weight (hA : A.fields.Compatible) (hd : 0 < h+t) :
    (defectEta hA hd hc g δ).val =
      ((theory G.odd A r).eta hd (compatible G.odd A hA r) (P.withLoop (loopSign (h+t))) δ).val +
        (-1 : ℂ) ^ (h+t) • weightEta B Y (masterOrientation h t r s) := by
  rw [defectEta_eq hA hd hc B Y, ← mixedEta_eq_weight B Y _ hc]
  rfl

end Coupling

end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.IntrinsicWeightEta
public import HTProof.Fields.OrientedCharge
public import HTProof.Universal.IntrinsicEdge

/-!
# The vector field on a defect without fields of its own, with the integrals as weights

Layer F, for statement D8 of `SPEC.md`, section 7, for a defect without fields of its own. The only
condition on the dimensions is `r+s > 0`, so the defect can be a point. All edges are bulk edges.

In `OrientedWickTheory.lean` the weight of a graph in the vector field `defectEta` is a polynomial
that is only known to exist, by the limit of the boundary terms at small scales. Here the weights
are the convergent integrals `I_Γ` of statement U6, the same ones as for a defect with its own
fields. `defectEta_eq_weight`: the vector field is `(-1)^(h+t)` times

  `∑_n 1/n! ∑_e ∑_q ħ^(b₁(Γ)) χ'(Γ) σ(Γ) ⟨q⟩ I_Γ(∂; z) ▷ (O_1, …, O_n)_q`.

The notation is that of `IntrinsicWeightEta.lean`: `e` runs over the tuples of terms of the two
couplings, `q` over the matchings of their letters with a tight graph (`weightTerm`), and
`contraction` contracts the letters with the integral. A graph without bulk vertices is not tight.
If the defect is a point, the integral runs over the positions of the bulk vertices, and `σ(Γ)` is
`1`.

The weights agree with those for a defect with fields and a graph without defect edges
(`action_mixedPoly_empty`), so the proof is that of `IntrinsicWeightEta.lean`.

The sum runs over all orders of the vertices. The sum of `SPEC.md`, with the bulk vertices first, is
in `OrientedWeightOrdered.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Oriented

open Operator JetWord Koszul Graph TensorProduct
open Graph.Defect.Intrinsic (integralPoly relativePoly wholeSign)
open Intrinsic (Orientation contraction masterOrientation)
open scoped Classical

variable {ι σ J : Type} [LinearOrder σ] {h t r s k n m : ℕ}

variable {R : Type} [Ring R] [Algebra ℂ R] (D : Finset (Fin (n+1)))
  (G : PairingData ι (h+r) (t+s))

section Term

variable (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R)

/-- **The contribution of a matching** `p` of the letters of the operators `x`, for a defect without
fields of its own. All edges are bulk edges. The map `Marked.pack` turns a polynomial in the
derivatives of the letters into an interaction on the defect: a monomial gives the class of the
product of the letters with these derivatives (`Marked.pack_monomial`). -/
def weightTerm (p : Matching (JetWord.owner x)) : Local G.odd h r ⊗[ℂ] R :=
  let y := JetWord.labels x
  let Γ := graph p
  if hp : Γ.Connected ∧ 0 < (unused p).card ∧ D.Nonempty ∧ Dᶜ.Nonempty ∧
      Graph.Defect.Intrinsic.Laman D Γ ∅ h t r s then
    (χ D Γ ∅ * wholeSign D h t r s * wickFactor (oddPlaces G.odd y) (G.fields.coeff y) p) •
      (Marked.pack G.odd h t r (y ∘ freeLabel p) hp.2.1
        (contraction D (freeOwner p) Γ t s
          (differences _ _ _ (arrange p (tensorJets (jets x))))) ⊗ₜ[ℂ]
        (ℏ ^ loops (n+1) p.val.card * collect (degree G.odd ∘ x) u c Finset.univ))
  else 0

end Term

section Integral

variable [Fintype σ] [Fintype J] (hd : D.Nonempty) (hu : Dᶜ.Nonempty) (hc : 0 < r+s)
  (φ : TestField G.odd (h+r) (t+s) σ J)

include hu

/-- The chosen polynomial and the integral `I_Γ` give interactions with the same value on all test
fields. -/
theorem integral_outputSymbol (w : Fin k → Fin (n+1)) (Γ : Graph (n+1) m) (hg : Γ.Connected)
    (a : Fin k → ι) (hk : 0 < k) (Q : EdgeJets m (Fin k) (h+r)) :
    integral G.odd h t r s φ (realize G.odd h t r a hk (outputSymbol D hd w Γ hg hc t Q)) =
      if Graph.Defect.Intrinsic.Laman D Γ ∅ h t r s then
        wholeSign D h t r s • integral G.odd h t r s φ (Marked.pack G.odd h t r a hk
          (contraction D w Γ t s Q))
      else 0 := by
  have h1 (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
      integral G.odd h t r s φ (realize G.odd h t r a hk (edgeSymbol D hd w Γ hg hc t q l)) =
        integral G.odd h t r s φ (realize G.odd h t r a hk
          (variablesOf l * substitute w _ (integralPoly D Γ ∅ q.get t s))) := by
    rw [integral_realize, integral_realize]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
    rw [edgeSymbol, ← action_substitute, ← action_substitute]
    exact (Graph.Defect.Intrinsic.action_mixedPoly_empty hg hd hu hc _ _).trans
      (Graph.Defect.Intrinsic.action_mixedPoly hg hd hu (Finset.empty_subset _) hc _ _)
  simp only [outputSymbol, map_sum, map_smul, h1]
  split
  · rename_i hl
    simp only [contraction, Marked.pack, map_sum, map_smul, LinearMap.smul_apply,
      Finset.smul_sum, Graph.Defect.Intrinsic.integralPoly_eq hl, mul_smul_comm, smul_smul]
    exact Finset.sum_congr rfl fun p _ => congrArg (· • _) (by ring)
  · rename_i hl
    simp only [Graph.Defect.Intrinsic.integralPoly_zero _ hl, map_zero, mul_zero, smul_zero,
      Finset.sum_const_zero]

variable (χ : Orientation) (ℏ : R) (x : Fin (n+1) → JetWord ι (h+r)) (u : Fin (n+1) → ℕ)
  (c : Fin (n+1) → R)

/-- On all test fields the two forms of the contribution of a matching agree. -/
theorem integral_etaTerm (p : Matching (JetWord.owner x)) :
    (integral G.odd h t r s φ).rTensor R (χ D (graph p) ∅ • etaTerm D hd hc G ℏ x u c p) =
      (integral G.odd h t r s φ).rTensor R (weightTerm D G χ ℏ x u c p) := by
  unfold etaTerm weightTerm
  dsimp only
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [dite_eq_right hp, dite_eq_right fun hh => hp ⟨hh.1, hh.2.1⟩, smul_zero]
  rw [dite_eq_left hp, map_smul, map_smul, LinearMap.rTensor_tmul,
    integral_outputSymbol D G hd hu hc φ]
  by_cases hl : Graph.Defect.Intrinsic.Laman D (graph p) ∅ h t r s
  · rw [ite_eq_left hl, dite_eq_left ⟨hp.1, hp.2, hd, hu, hl⟩, map_smul, LinearMap.rTensor_tmul,
      ← TensorProduct.smul_tmul', smul_smul, smul_smul]
    exact congrArg (· • _) (by ring)
  · rw [ite_eq_right hl, dite_eq_right fun hh => hl hh.2.2.2.2, zero_tmul, smul_zero, smul_zero,
      map_zero]

end Integral

section Coupling

variable {G} {P : Parameters R} {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd P h t r}
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (labels G.odd h t r) P (h+t) δ)
  (χ : Orientation) (hc : 0 < r+s)

/-- The term of a tuple in the sum `etaOf`. -/
def tupleEta (e : Fin (n+1) → B.Index ⊕ Y.Index) : Local G.odd h r ⊗[ℂ] R :=
  if hd : (marked e).Nonempty then
    ∑ p, χ (marked e) (graph p) ∅ • etaTerm (marked e) hd hc G P.hbar
      (Sum.elim B.word (liftWord ∘ Y.word) ∘ e) (Sum.elim B.parity Y.parity ∘ e)
      (Sum.elim B.coeff Y.coeff ∘ e) p
  else 0

/-- The term of a tuple with the integrals `I_Γ` as weights. -/
theorem tupleEta_eq_weight (hn : 0 < n) (e : Fin (n+1) → B.Index ⊕ Y.Index) :
    tupleEta B Y χ hc e = ∑ p, weightTerm (marked e) G χ P.hbar
      (Sum.elim B.word (liftWord ∘ Y.word) ∘ e) (Sum.elim B.parity Y.parity ∘ e)
      (Sum.elim B.coeff Y.coeff ∘ e) p := by
  unfold tupleEta
  by_cases hd : (marked e).Nonempty
  swap
  · rw [dite_eq_right hd]
    exact (Finset.sum_eq_zero fun p _ => dite_eq_right fun hh => hd hh.2.2.1).symm
  rw [dite_eq_left hd]
  by_cases hu : (marked e)ᶜ.Nonempty
  · refine sub_eq_zero.mp ((integral_eq_zero_iff G.odd t s _).mp fun φ => ?_)
    rw [map_sub, sub_eq_zero, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ => integral_etaTerm _ G hd hu hc φ χ _ _ _ _ p
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [weightTerm, dite_eq_right fun hh => hu hh.2.2.2.1]
    by_cases hp : (graph p).Connected
    · rw [etaTerm_tight G _ hd _ _ _ _ p hc (not_tight_full hp hd hu (by omega) hc), smul_zero]
    · rw [show etaTerm (marked e) hd hc G P.hbar _ _ _ p = 0 from dite_eq_right fun h => hp h.1,
        smul_zero]

/-- **The sum over the graphs with the integrals `I_Γ` as weights**, for a defect without fields of
its own. -/
def weightEta : Local G.odd h r ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (P.bound-2), (Nat.factorial (k+2) : ℂ)⁻¹ •
    ∑ e : Fin (k+2) → B.Index ⊕ Y.Index, ∑ p,
      weightTerm (marked e) G χ P.hbar (Sum.elim B.word (liftWord ∘ Y.word) ∘ e)
        (Sum.elim B.parity Y.parity ∘ e) (Sum.elim B.coeff Y.coeff ∘ e) p

/-- The sum over the graphs with the polynomials of `OrientedWickTheory.lean` is the sum with the
integrals `I_Γ`. -/
theorem etaOf_eq_weight : etaOf B Y χ hc = weightEta B Y χ :=
  Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ =>
    tupleEta_eq_weight B Y χ hc (Nat.succ_pos k) e)

/-- **The vector field of statement D8 on the coupling of a defect without fields of its own.** -/
theorem defectEta_eq_weight (hG : G.fields.Compatible) : (defectEta hc g δ).val =
    (-1 : ℂ) ^ (h+t) • weightEta B Y (masterOrientation h t r s) := by
  rw [defectEta_eq B Y hG hc, ← etaOf_eq_weight B Y _ hc]
  rfl

end Coupling

end HTProof.Pairing.Defect.Oriented
end

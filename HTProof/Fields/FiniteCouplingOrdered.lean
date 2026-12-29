module

public import HTProof.Fields.FiniteCouplingValues
public import HTProof.Fields.IntrinsicWeightOrdered

/-!
# The vector field for couplings which need not be small, in the form of `SPEC.md`

Layer F, for statement D12 of `SPEC.md`, section 7. Let `p = h+t` be the dimension of the defect.
`FiniteCoupling.eta_eq_ordered`: for any presentations of the couplings and every `N` which is at
least `Finite.vertexBound`, the vector field on the coupling of the defect is the eta function of
the theory on the defect, with the loop parameter multiplied by `loopSign p`, plus `(-1)^p` times

  `∑_(b, a ≥ 1) 1/(a! b!) ∑_q ħ^(b₁(Γ)) χ'(Γ) σ(Γ) ⟨q⟩ I_Γ(∂; z) ▷ (g, …, g, δ, …, δ)_q`

(`Finite.orderedEta`). The sums run over `b, a ≤ N`. The terms are those of statement D8: `Γ` is the
tight graph of the matching `q`, `⟨q⟩` is the Wick factor, all signs are written out, and the
weights are the convergent integrals `I_Γ` (`IntrinsicWeightOrdered.lean`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct
open Operator.PairingData (loopSign)
open scoped Classical

variable {ι κ R : Type} {h t r s : ℕ} [Ring R] [Algebra ℂ R] {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- **The vector field as in `SPEC.md`**, for families of words: the sum over all orders of the
vertices with the factor `1/n!` is the sum over the sorted ones with the factor `1/(a! b!)`. -/
theorem Finite.eta_eq_ordered {b : Family ι (h+r) R} {y : Family (Label ι κ r) h R}
    (hb : b.Small P) (hy : SmallOnDefect P y) (h1 : b.Homogeneous G P (h+r+(t+s)))
    (h2 : y.Homogeneous (theory G.odd A r) P (h+t)) (ℏ : R) (hG : G.fields.Compatible)
    (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) {N : ℕ} (hN : vertexBound P b ≤ N) :
    eta (G := G) (A := A) ℏ b y hd hc N =
      (theory G.odd A r).finiteEta hd (loopSign (h+t) • ℏ) y.word y.parity y.coeff N +
        (-1 : ℂ)^(h+t) • orderedEta G A ℏ b y N :=
  congrArg (fun x => _ + (-1 : ℂ)^(h+t) • x) (sum_etaTuple h1 h2 ℏ hG hA hd hc fun _ e hn =>
    etaTuple_eq_zero ℏ _ hb hy e (hN.trans hn) hc)

/-- **The vector field of statement D12 on the coupling of the defect, as in `SPEC.md`**, for any
presentations of the couplings and every sufficiently large bound `N`. -/
theorem FiniteCoupling.eta_eq_ordered {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}
    (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    (B : Presentation G P (h+r+(t+s)) g) {y : Family (Label ι κ r) h R}
    (hy : Presents G A P y δ.val) {N : ℕ} (hN : Finite.vertexBound P (.ofPresentation B) ≤ N) :
    (FiniteCoupling.eta hd hc g δ).val =
      (theory G.odd A r).finiteEta hd (loopSign (h+t) • P.hbar) y.word y.parity y.coeff N +
        (-1 : ℂ)^(h+t) • Finite.orderedEta G A P.hbar (.ofPresentation B) y N :=
  (FiniteCoupling.eta_eq hA hd hc B hy hN).trans <|
    Finite.eta_eq_ordered (Family.small_presentation B) hy.small (Family.homogeneous_presentation B)
      hy.homogeneous P.hbar hG hA hd hc hN

end HTProof.Pairing.Defect.Intrinsic
end

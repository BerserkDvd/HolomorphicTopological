module

public import HTProof.Fields.IntrinsicJetPolynomial
public import HTProof.Fields.IntrinsicJetRule
public import HTProof.Fields.IntrinsicPermutationDescent

/-!
# The mixed terms of the vector field are defined on couplings

Layer F, for statement D8 of `SPEC.md`, section 7, for a defect with fields of its own. The sum over
the tight graphs with both kinds of vertices is defined for presentations of the couplings by words.
If the summand is graded symmetric in the letters (`WordSum.PolynomialExchange`), the sum depends
only on the couplings (`mixed_of_exchange`). This is so for the signs `faceOrientation`
(`mixed_independent`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open scoped Classical
open Operator JetWord Koszul TensorProduct

set_option maxHeartbeats 1000000

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {g : G.SpaceAt P (h+r+(t+s))}
  {δ : Coupling G.odd A P r} {B B' : Presentation G P (h+r+(t+s)) g}
  {Y Y' : Presentation (theory G.odd A r) P (h+t) δ} (χ : Orientation) (hc : 0 < r+s)

/-- The term of an order is the same for two presentations if they have the same letters with their
derivatives, or if the summand is unchanged by exchanges of neighbouring letters. -/
theorem order_of_jets_or_exchange (k : ℕ)
    (h : (B.jetData = B'.jetData ∧ Y.jetData = Y'.jetData) ∨
      WordSum.Adjacent G A χ hc P.hbar (k+1)) :
    etaOrder B Y χ hc k = etaOrder B' Y' χ hc k := by
  rw [WordSum.order,WordSum.order,
    show WordSum.rule G A χ hc P.hbar = (WordSum.letters G A χ hc P.hbar (k+1)).rule from
      funext (WordSum.rule_eq G A χ hc P.hbar),JetKernel.ordered_congr _ B B' Y Y' h]

/-- The term of an order depends only on the couplings, if the summand is graded symmetric in the
letters. -/
theorem order_of_exchange (k : ℕ) (he : WordSum.PolynomialExchange G A χ hc (k+1)) :
    etaOrder B Y χ hc k = etaOrder B' Y' χ hc k :=
  order_of_jets_or_exchange χ hc k (.inr (WordSum.specialize _ _ _ _ _ he))

/-- **The mixed terms of the vector field depend only on the couplings**, if the summands are graded
symmetric in the letters. -/
theorem mixed_of_exchange
    (he : ∀ k < P.bound-2, WordSum.PolynomialExchange G A χ hc (k+1)) :
    mixedEta B Y χ hc = mixedEta B' Y' χ hc :=
  Finset.sum_congr rfl fun k hk => order_of_exchange χ hc k (he k (Finset.mem_range.mp hk))

end HTProof.Pairing.Defect.Intrinsic

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct OddExtension Filter Topology
open scoped Classical

set_option maxHeartbeats 800000

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t} (hd : 0 < h+t) (hc : 0 < r+s) {P : Parameters R}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r} (B : Presentation G P (h+r+(t+s)) g)
  (Y : Presentation (theory G.odd A r) P (h+t) δ)
include hd in
/-- With the signs `faceOrientation` the summands are graded symmetric in the letters. -/
theorem face_polynomial_exchange (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (n : ℕ) : WordSum.PolynomialExchange G A (faceOrientation h t r s) hc n :=
  Momentum.polynomial_exchange G A _ hc (Momentum.face_exchange G A hd hc)

include hd in
/-- So with these signs the mixed terms do not depend on the presentations of the couplings. -/
theorem mixed_independent (B' : Presentation G P (h+r+(t+s)) g)
    (Y' : Presentation (theory G.odd A r) P (h+t) δ) :
    mixedEta B Y (faceOrientation h t r s) hc =
      mixedEta B' Y' (faceOrientation h t r s) hc :=
  mixed_of_exchange _ hc (fun _ _ => face_polynomial_exchange hd hc G A _)

end HTProof.Pairing.Defect.Intrinsic

end

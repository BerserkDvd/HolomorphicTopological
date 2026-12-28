module

public import HTProof.Fields.DeformationSlots
public import HTProof.Fields.IntrinsicJetSlot
public import HTProof.Fields.IntrinsicPermutationDescent

/-!
# The mixed terms of the vector field depend on the couplings only

Layer F, section 7 of `SPEC.md`. The sum over the tight graphs with both kinds of vertices is defined
on the interactions, for a defect with fields of its own.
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

theorem order_of_jets_or_exchange (k : ℕ)
    (h : (B.jetData = B'.jetData ∧ Y.jetData = Y'.jetData) ∨
      WordSum.Adjacent G A χ hc P.hbar (k+1)) :
    etaOrder B Y χ hc k = etaOrder B' Y' χ hc k := by
  rw [WordSum.order,WordSum.order]
  congr 1
  apply Defect.WordSum.congr_slots
  intro z v p q
  obtain ⟨F,H,hF,hH,hs⟩ := WordSum.actions G A χ hc P.hbar z v
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [WordSum.rule_apply,WordSum.letter,Sum.map_inl,Sum.map_inr,
    Sum.elim_inl,Sum.elim_inr,hF,hH]
  rcases h with ⟨hb,hy⟩ | he
  · exact congrArg₂ (· + ·) (F.sum_eq _ hb) (H.sum_eq _ hy)
  · exact congrArg₂ (· + ·) (F.sum_eq_of_exchange _ (hs he).1 B B')
      (H.sum_eq_of_exchange _ (hs he).2 Y Y')

theorem order_of_exchange (k : ℕ) (he : WordSum.PolynomialExchange G A χ hc (k+1)) :
    etaOrder B Y χ hc k = etaOrder B' Y' χ hc k :=
  order_of_jets_or_exchange χ hc k (.inr (WordSum.specialize _ _ _ _ _ he))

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
theorem face_polynomial_exchange (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
    (n : ℕ) : WordSum.PolynomialExchange G A (faceOrientation h t r s) hc n :=
  Momentum.polynomial_exchange G A _ hc (Momentum.face_exchange G A hd hc)

include hd in
theorem mixed_independent (B' : Presentation G P (h+r+(t+s)) g)
    (Y' : Presentation (theory G.odd A r) P (h+t) δ) :
    mixedEta B Y (faceOrientation h t r s) hc =
      mixedEta B' Y' (faceOrientation h t r s) hc :=
  mixed_of_exchange _ hc (fun _ _ => face_polynomial_exchange hd hc G A _)

end HTProof.Pairing.Defect.Intrinsic

end

module

public import HTProof.Fields.EtaDescent
public import HTProof.Fields.CouplingPresentation

/-!
# Eta on the space of couplings

Layers F and D, statements F2 and D1. Each value of eta is a class
in the opposite parity with coefficients in the square of the
ideal. Any presentation and any bound on nilpotence compute it.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator Operator.JetWord TensorProduct
open scoped Classical

/-- Only the properties used for evaluating eta. The bound need
not be minimal and the loop parameter need not be nilpotent. -/
structure Parameters (R : Type) [Ring R] [Algebra ℂ R] where
  parity : R →ₐ[ℂ] R
  invol : Function.Involutive parity
  graded : GradedCommutes (eigen parity)
  ideal : Ideal R
  stable : ∀ x ∈ ideal, parity x ∈ ideal
  bound : ℕ
  nil : ideal^bound = ⊥
  hbar : R
  central : ∀ x, Commute hbar x
  even : parity hbar = hbar

/-- A power of the ideal is zero if its exponent is at least the bound. -/
theorem Parameters.nil_of_le {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {n : ℕ}
    (hn : P.bound ≤ n) : P.ideal^n = ⊥ :=
  eq_bot_iff.mpr ((Ideal.pow_le_pow_right hn).trans P.nil.le)

namespace Operator.PairingData

variable {R ι β : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible) (P : Parameters R)

/-- The couplings over `P` of total parity `d`: elements of `In ⊗ R` with coefficients in the
ideal. -/
abbrev SpaceAt (d : ℕ) := ↥(couplings P.parity G.odd H P.ideal d)

variable (g : G.SpaceAt P (H+T))

include hG in
theorem eta_exists :
    ∃ z : G.SpaceAt P (H+T+1), z.val ∈ couplings P.parity G.odd H (P.ideal^2) (H+T+1) ∧
      ∀ {β : Type} [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ},
        P.ideal^m = ⊥ →
        (∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T)) →
        (∀ i, c i ∈ P.ideal) → (∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i) →
        G.present X c = g.val → z.val = G.finiteEta hd P.hbar X v c m := by
  obtain ⟨γ,_,Y,u,r,hq,hr,hs,he⟩ :=
    G.coupling_presentation P.parity P.ideal (H+T) P.invol P.stable g.prop
  have hz := G.finiteEta_mem hd P.hbar Y u r P.parity P.ideal hq hr P.even hs P.bound
  refine ⟨⟨_,couplings_mono _ _ _ _ (Ideal.pow_le_self (by decide)) hz⟩,hz,?_⟩
  intro β _ X v c m hm hp hc ht h
  exact (G.finiteEta_congr hd P.hbar (eigen P.parity) Y u r X v c hG P.graded
    hq hp hs ht (he.trans h.symm) P.bound).trans
    (G.finiteEta_independent hd P.hbar X v c P.nil hm hc)

/-- **The vector field eta** on the couplings: the sum over `n ≥ 2` of `1/n!` times the bracket of
`n` copies of `g`. It is finite because the ideal is nilpotent, and any presentation of `g` computes
it (`eta_eq`). It does not contain the sign `χ` of `SPEC.md`. This sign is a change of the loop
parameter, see `Bulk.signed`. -/
def eta (hd : 0 < H+T) (hG : G.fields.Compatible) (P : Parameters R)
    (g : G.SpaceAt P (H+T)) : G.SpaceAt P (H+T+1) :=
  (G.eta_exists hd hG P g).choose

theorem eta_quadratic :
    (G.eta hd hG P g).val ∈ couplings P.parity G.odd H (P.ideal^2) (H+T+1) :=
  (G.eta_exists hd hG P g).choose_spec.1

theorem eta_eq [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) {m : ℕ}
    (hm : P.ideal^m = ⊥)
    (hp : ∀ i, (-1 : ℂ)^(degree G.odd (X i) + v i) = (-1 : ℂ)^(H+T))
    (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ)^v i • c i)
    (he : G.present X c = g.val) :
    (G.eta hd hG P g).val = G.finiteEta hd P.hbar X v c m :=
  (G.eta_exists hd hG P g).choose_spec.2 X v c hm hp hc ht he

end Operator.PairingData
end HTProof.Pairing
end

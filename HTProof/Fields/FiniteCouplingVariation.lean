module

public import HTProof.Fields.FiniteCouplingValues
public import HTProof.Fields.PlaneWaveSquare

/-!
# D1 and D3 for couplings on a defect which need not be small

Layer D, for statement D12 of `SPEC.md`, section 7. For all couplings on the defect the anomaly of
the effective action is its variation along the vector field (`FiniteCoupling.anomaly_variation`),
and the vector field squares to zero (`FiniteCoupling.square_zero`).

For small couplings these are the statements `wickAnomaly_variation` and `Intrinsic.square_zero`.
The general case follows from the principle `zero_of_small`. Let `X (g, δ)` be an expression in the
couplings which commutes with morphisms of parameter algebras, and which is zero for small
couplings. Consider the coupling `ζ δ` over the polynomials in `ζ`. For every nilpotent value of `ζ`
it is small, so `X (g, ζ δ)` is zero for all nilpotent values of `ζ`. Hence it is zero, and one can
put `ζ = 1`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul OddExtension Operator.PairingData
open Polynomial (monomial)
open Quantum (Change transport coeff_change prolong_shift)
open scoped Classical

section Change

variable {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R}
  {Q : Parameters V}

/-- A coupling with constant coefficients does not depend on the value of `ζ`. -/
theorem transport_constants {ν : Type} {H T : ℕ} (F : PairingData ν H T) (g : F.SpaceAt P (H+T))
    (f : Change P Q) (x : V) (hx : Q.parity x = x) :
    transport F (P.specialize f x hx) (transport F P.constants g) = transport F f g := by
  refine Subtype.ext ?_
  change (P.specialize f x hx).alg.toLinearMap.lTensor _
    (P.constants.alg.toLinearMap.lTensor _ g.val) = f.alg.toLinearMap.lTensor _ g.val
  rw [← LinearMap.lTensor_comp_apply]
  exact congrArg (fun u : R →ₗ[ℂ] V => u.lTensor _ g.val)
    (LinearMap.ext (P.specialize_C f x hx))

/-- A coupling with constant coefficients at `ζ = 1` is the original coupling. -/
theorem transport_atOne {ν : Type} {H T : ℕ} (F : PairingData ν H T) (g : F.SpaceAt P (H+T)) :
    transport F P.atOne (transport F P.constants g) = g :=
  (transport_constants F g (Deformation.identity P) 1 _).trans
    (Subtype.ext (LinearMap.lTensor_id_apply (In F.odd H) R g.val))

end Change

namespace Defect.Intrinsic.FiniteCoupling

variable {ι κ σ J R V : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ}
  [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V] {P : Parameters R} {Q : Parameters V}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

section Multiple

/-- **The coupling `ζ δ`** over the polynomials in `ζ`. -/
def multiple (δ : FiniteCoupling G A P) : FiniteCoupling G A P.polynomial :=
  ⟨((monomial 1).restrictScalars ℂ).lTensor _ δ.val, let ⟨_, h1⟩ := δ.prop; ⟨_, h1.multiple⟩⟩

/-- For `ζ = 1` the coupling `ζ δ` is `δ`. -/
theorem multiple_one (δ : FiniteCoupling G A P) :
    δ.multiple.transport P.atOne = δ := by
  refine Subtype.ext ((LinearMap.lTensor_comp_apply ..).symm.trans ?_)
  rw [show P.atOne.alg.toLinearMap ∘ₗ (monomial 1).restrictScalars ℂ = LinearMap.id from
    LinearMap.ext (P.atOne_monomial 1), LinearMap.lTensor_id_apply]

/-- For a value of `ζ` in the ideal the coupling `ζ δ` is small. -/
theorem multiple_small (δ : FiniteCoupling G A P) (f : Change P Q) {x : V}
    (hx : Q.parity x = x) (hm : x ∈ Q.ideal) :
    ∃ ε : Coupling G.odd A Q r, δ.multiple.transport (P.specialize f x hx) = .ofSmall ε :=
  let ⟨y, h1⟩ := δ.prop
  ⟨⟨_, (h1.multiple.map (P.specialize f x hx)).mem (y.multiple_small f hx hm)⟩, rfl⟩

/-- **From small couplings to all couplings.** Let `X g δ` be defined for all couplings over all
parameter algebras. Suppose that it commutes with morphisms of parameter algebras, and that it is
zero for small couplings on the defect. Then it is zero for all couplings on the defect. -/
theorem zero_of_small {M : Type} [AddCommGroup M] [Module ℂ M]
    (X : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}, G.SpaceAt Q (h+r+(t+s)) →
      FiniteCoupling G A Q → M ⊗[ℂ] V)
    (natural : ∀ {V W : Type} [Ring V] [Algebra ℂ V] [Ring W] [Algebra ℂ W] {Q : Parameters V}
      {Q' : Parameters W} (f : Change Q Q') (g : G.SpaceAt Q (h+r+(t+s)))
      (δ : FiniteCoupling G A Q), f.alg.toLinearMap.lTensor M (X g δ) =
        X (Quantum.transport G f g) (δ.transport f))
    (small : ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
      (g : G.SpaceAt Q (h+r+(t+s))) (δ : Coupling G.odd A Q r), X g (.ofSmall δ) = 0)
    (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P) : X g δ = 0 := by
  have h1 : X (Quantum.transport G P.constants g) δ.multiple = 0 := by
    refine P.polynomial_separate _ fun Q f x hx hm => ?_
    obtain ⟨ε, hε⟩ := δ.multiple_small f hx hm
    rw [natural, hε]
    exact small _ ε
  have h2 := natural P.atOne (Quantum.transport G P.constants g) δ.multiple
  rw [h1, map_zero, δ.multiple_one, transport_atOne] at h2
  exact h2.symm

end Multiple

variable (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)

section Shift

variable (f : Change P Q) (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)

/-- The couplings shifted along the vector field commute with morphisms of the parameters. -/
theorem shift_bulk_natural :
    Quantum.transport G f.prolong (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)) =
      G.shiftCoupling Q (Quantum.transport G f g)
        (bulkEta hG (dim_pos hc) (Quantum.transport G f g)) :=
  Subtype.ext ((prolong_shift G f g.val _).trans
    (congrArg (fun z => _ + G.moveTheta Q z) (bulkEta_natural hG hc f g)))

include hA in
/-- The shifted coupling on the defect commutes with morphisms of the parameters. -/
theorem shift_natural : (δ.shift (eta hd hc g δ)).transport f.prolong =
    (δ.transport f).shift (eta hd hc (Quantum.transport G f g) (δ.transport f)) :=
  Subtype.ext ((prolong_shift (theory G.odd A r) f δ.val _).trans
    (congrArg (fun z => _ + (theory G.odd A r).moveTheta Q z) (eta_natural hA hd hc f g δ)))

end Shift

section Identities

variable (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  {g : G.SpaceAt P (h+r+(t+s))} {δ : FiniteCoupling G A P}
  (B : Defect.Presentation G P (h+r+(t+s)) g) {y : Family (Label ι κ r) h R}
  (hy : Presents G A P y δ.val) {N : ℕ} (hN : Finite.vertexBound P (.ofPresentation B) ≤ N)

include hG hA hd hc hy hN in
/-- **D3.** The anomaly, computed from any presentation of the couplings, is the variation of the
action along the vector field, for all couplings: minus the coefficient of `θ` on the right. This is
the coefficient of `θ` on the left because the action is even, which is not a theorem here. -/
theorem anomaly_variation {L : ℝ} (hL : 0 < L) :
    Finite.anomaly φ ψ P.hbar (.ofPresentation B) y N L =
      -(coeff P.parity).lTensor _ (action (P := P.extend) φ ψ
        (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g)) (δ.shift (eta hd hc g δ)) L) := by
  rw [← anomaly_eq hG hA hd hc φ ψ B hy hN hL, eq_neg_iff_add_eq_zero]
  refine zero_of_small (fun {_} _ _ {Q} g δ => anomaly φ ψ g δ L +
    (coeff Q.parity).lTensor _ (action (P := Q.extend) φ ψ
      (G.shiftCoupling Q g (bulkEta hG (dim_pos hc) g)) (δ.shift (eta hd hc g δ)) L))
    (fun f g δ => ?_) (fun g δ => ?_) g δ
  · rw [map_add, anomaly_natural hG hA hd hc φ ψ f g δ hL, coeff_change,
      action_natural (P := Parameters.extend _) hG hA hd hc φ ψ f.prolong _ _ hL,
      shift_bulk_natural hG hc, shift_natural hA]
  · obtain ⟨B⟩ := presentation_exists G _ _ g
    obtain ⟨Y⟩ := presentation_exists (theory G.odd A r) _ _ δ
    rw [anomaly_ofSmall hG hA hd hc φ ψ g δ B Y hL, eta_ofSmall hA,
      shift_ofSmall, action_ofSmall hG hA hd hc φ ψ _ _ hL,
      wickAnomaly_variation hG hA hd hc B Y φ ψ hL, neg_add_cancel]

omit [LinearOrder σ] [Fintype σ] [Fintype J] in
variable (g δ) in
include hG hA in
/-- **D1.** The vector field squares to zero. This is the component on the defect. The component in
the bulk does not depend on `δ`, and for it see `Intrinsic.square_zero`. -/
theorem square_zero : (coeff P.parity).lTensor _
    (eta (P := P.extend) hd hc (G.shiftCoupling P g (bulkEta hG (dim_pos hc) g))
      (δ.shift (eta hd hc g δ))).val = 0 := by
  refine zero_of_small (fun {_} _ _ {Q} g δ => (coeff Q.parity).lTensor _
    (eta (P := Q.extend) hd hc (G.shiftCoupling Q g (bulkEta hG (dim_pos hc) g))
      (δ.shift (eta hd hc g δ))).val) (fun f g δ => ?_) (fun g δ => ?_) g δ
  · rw [coeff_change, eta_natural (P := Parameters.extend _) hA hd hc f.prolong,
      shift_bulk_natural hG hc, shift_natural hA]
  · rw [eta_ofSmall hA, shift_ofSmall, eta_ofSmall hA]
    exact (Intrinsic.square_zero hG hA hd hc g δ).2

end Identities

end Defect.Intrinsic.FiniteCoupling
end HTProof.Pairing
end

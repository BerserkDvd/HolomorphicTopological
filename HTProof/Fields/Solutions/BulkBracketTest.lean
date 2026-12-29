module

public import HTProof.Fields.Solutions.BracketTest
public import HTProof.Fields.Solutions.BulkSolution
public import HTProof.Fields.HeatExistence

/-!
# Two perturbations of a bulk theory, and the bracket

Layer D, for statements D4 and D5 of `SPEC.md`, section 5. Let `g` be a zero of eta, and let `X` and
`Y` be interactions of the degrees `m` and `n`. Consider the couplings `g + X ξ + Y ζ` with
infinitesimal parameters `ξ` and `ζ`, written on the right, without a term in `ξ ζ`
(`PairingData.pairPerturb`). They satisfy the master equation at one scale `L > 0`, for all `ξ` and
`ζ` and after all changes of the parameters, if and only if `X` and `Y` are closed and their bracket
is zero (`PairingData.wick_pair_iff`). For one fixed pair of parameters the master equation gives
only the product of the bracket with `ξ ζ`, which can be zero for a bracket which is not zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Quantum

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

namespace Operator.PairingData

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible)

/-- **The coupling `g + X ξ + Y ζ`** with infinitesimal parameters on the right, where `g`, `X` and
`Y` are mapped to the new parameters by the change `f`. Only the parts of `X` and `Y` of the right
degrees enter (`PairingData.multiple`). -/
def pairPerturb {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (g : G.SpaceAt P (H+T)) (X Y : In G.odd H ⊗[ℂ] R) (f : Change P Q)
    {m n : ℕ} {ξ ζ : V} (hξ : Q.IsInfinitesimal m ξ) (hζ : Q.IsInfinitesimal n ζ) :
    G.SpaceAt Q (H+T) :=
  transport G f g + (G.multiple hξ (f.alg.toLinearMap.lTensor _ X) +
    G.multiple hζ (f.alg.toLinearMap.lTensor _ Y))

/-- **Two perturbations and the master equation.** The couplings `g + X ξ + Y ζ` satisfy the master
equation at the scale `L`, for all infinitesimal parameters and after all changes of the parameters,
if and only if `X` and `Y` are closed and their bracket is zero. -/
theorem wick_pair_iff (P : Parameters R) (g : G.SpaceAt P (H+T))
    (hg : G.eta hd hG (P.withLoop (loopSign (H+T))) g = 0)
    {m n : ℕ} {X Y : In G.odd H ⊗[ℂ] R} (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y)
    (L : ℝ) (hL : 0 < L) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q) {ξ ζ : V}
      (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ)
      {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
      G.wickDefect φ Q (G.pairPerturb g X Y f hξ hζ) hG hd L = 0) ↔
      G.differential hd hG (P := P.withLoop (loopSign (H+T))) g X = 0 ∧
      G.differential hd hG (P := P.withLoop (loopSign (H+T))) g Y = 0 ∧
      (G.homologicalField hd hG hg).bracket X Y = 0 := by
  let D := G.homologicalField hd hG hg
  refine Iff.trans ?_ (detect_pair P (m+1) (n+1) ((-1 : ℂ) ^ ((m+1)*n))
    (pow_ne_zero _ (by norm_num)) _ _ _)
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ =>
    forall_congr' fun ζ => forall_congr' fun hξ => forall_congr' fun hζ => ?_
  refine (G.wick_consistency Q _ hG hd L hL).symm.trans ?_
  let t := loopSign (H+T)
  let k : Change (P.withLoop t) (Q.withLoop t) :=
    ⟨f.alg, f.ideal, f.graded, (map_smul f.alg t P.hbar).trans (congrArg (t • ·) f.hbar)⟩
  let c := G.multiple hξ (f.alg.toLinearMap.lTensor _ X) +
    G.multiple hζ (f.alg.toLinearMap.lTensor _ Y)
  have h := D.value_pair (m := m) (n := n) (X := X) (Y := Y) hX hY k (ξ := ξ) (ζ := ζ)
    ⟨hξ.small, hξ.parity, hξ.square⟩ ⟨hζ.small, hζ.parity, hζ.square⟩ (c := c)
    (congrArg₂ (· + ·) (multiple_val hξ (hX.change f)) (multiple_val hζ (hY.change f)))
  rw [Subtype.ext_iff, Submodule.coe_zero]
  change (D.value k c).val = 0 ↔ _
  rw [h]
  unfold D
  rw [G.homologicalField_differential]

end Operator.PairingData

end HTProof.Pairing
end

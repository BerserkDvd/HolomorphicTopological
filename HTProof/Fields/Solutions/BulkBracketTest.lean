module

public import HTProof.Fields.Solutions.BracketTest
public import HTProof.Fields.Solutions.BulkSolution
public import HTProof.Fields.HeatExistence

/-!
# Testing the bulk bracket with the heat master equation

D4 and D5 with two infinitesimal parameters. At a solution, test the *uncorrected*
sum of two homogeneous perturbations over all changes of parameters at one
positive scale. The linear terms detect the two differentials. The mixed term
detects the bracket itself. Testing a fixed pair of parameters would only detect
the bracket multiplied by ξζ, which can vanish even for a nonzero bracket.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Quantum

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

namespace Operator.PairingData

variable {ι : Type} {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H+T) (hG : G.fields.Compatible)

/-- The simultaneous perturbation of `g` by `X ξ + Y ζ` with the parameters on the right.
The arguments of `multiple` are projected to the corresponding degrees. -/
def pairPerturb {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V}
    (g : G.SpaceAt P (H+T)) (X Y : In G.odd H ⊗[ℂ] R) (f : Change P Q)
    {m n : ℕ} {ξ ζ : V} (hξ : Q.IsInfinitesimal m ξ) (hζ : Q.IsInfinitesimal n ζ) :
    G.SpaceAt Q (H+T) :=
  transport G f g + (G.multiple hξ (f.alg.toLinearMap.lTensor _ X) +
    G.multiple hζ (f.alg.toLinearMap.lTensor _ Y))

/-- The two perturbations solve the heat master equation together at scale `L`
over all parameter changes iff both are closed and their bracket vanishes.
There is no mixed correction to the coupling. -/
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

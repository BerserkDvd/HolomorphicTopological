module

public import HTProof.Fields.Wall.VectorField

/-!
# The linear part of the vector field for a wall

Layer D, for statements D5 and D13 of `SPEC.md`. Let `δ` be a coupling of a wall and `u` an odd
direction, that is, an interaction on the wall with small coefficients and with the parity of the
vector field. The linear part of the vector field at `δ` maps `u` to the coefficient of a new odd
parameter `θ` in the vector field for the coupling `δ + θ u` (`linearPart`). Its values are
interactions as well, so total derivatives and constants are dropped. For a local operator `O` on
the wall one takes the interaction `t O` with a background field `t`, which determines `O`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Koszul Operator.PairingData JetWord OddExtension
open scoped Classical

/-- The coefficient of `θ` in `θ u`, for `θ` on the right. -/
theorem coeff_moveTheta {ν R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {H T d : ℕ}
    (F : PairingData ν H T) (u : F.SpaceAt P d) :
    (coeff P.parity).lTensor _ (F.moveTheta P u.val) = (-1 : ℂ)^d • u.val := by
  rw [F.moveTheta_val, map_smul, coeff_mark_tensor]

namespace Defect.Intrinsic.Wall

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t : ℕ} {P : Parameters R}
  {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}

/-- **The linear part of the vector field for a wall** at the coupling `δ`: the coefficient of `θ`
in the vector field for the coupling `δ + θ u`, where `θ` is a new odd parameter. In the
coefficient `θ` stands on the right. -/
def linearPart (hd : 0 < h+t) (g₀ g₁ : G.SpaceAt P (h+0+(t+1))) (δ : FiniteCoupling G A P)
    (u : (theory G.odd A 0).SpaceAt P (h+t+1)) : Local G.odd A 0 ⊗[ℂ] R :=
  (coeff P.parity).lTensor _ (eta (P := P.extend) hd
    (Quantum.transport G (Quantum.inclusion P) g₀) (Quantum.transport G (Quantum.inclusion P) g₁)
      (δ.shift u)).val

end Defect.Intrinsic.Wall

end HTProof.Pairing
end

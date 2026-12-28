module

public import HTProof.Bulk.Heat
public import HTProof.Fields.Solutions.HomologicalParameters
public import HTProof.Fields.Solutions.BulkBracketTest

/-!
# The Taylor operations of the same bulk solution

The zero used for heat existence supplies all the data for the algebra. The
first derivative in the Leibniz and Jacobi identities is the tangent map used
in the heat master test. All three operations use the signed loop parameter.
-/

@[expose] public section
noncomputable section
namespace HTProof.Bulk

open HTProof.Pairing Operator
open scoped TensorProduct

/-- Rescale both loop parameters by the same Wick sign. The underlying map is unchanged. -/
def signedChange (H T : ℕ) {R V : Type} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
    {P : Parameters R} {Q : Parameters V} (f : Quantum.Change P Q) :
    Quantum.Change (signed H T P) (signed H T Q) :=
  ⟨f.alg, f.ideal, f.graded, (map_smul f.alg (PairingData.loopSign (H+T)) P.hbar).trans
    (congrArg (PairingData.loopSign (H+T) • ·) f.hbar)⟩

namespace Solution

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {G : PairingData ι H T}
  {hd : 0 < H+T} {hG : G.fields.Compatible} {P : Parameters R}
  {g : G.SpaceAt (signed H T P) (H+T)} (s : Solution G hd hG P g)
  {m n l : ℕ} {X Y Z : In G.odd H ⊗[ℂ] R}

/-- The field translated to the coupling of the heat solution. -/
def operations : HomologicalField G (signed H T P) :=
  G.homologicalField hd hG s.zero

/-- The first operation is the differential `G.differential` of D5. -/
theorem unary : s.operations.differential = G.differential hd hG (P := signed H T P) g :=
  G.homologicalField_differential hd hG s.zero

/-- The differential is a graded derivation of the bracket. -/
theorem derivation (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y) :
    let d := G.differential hd hG (P := signed H T P) g
    d (s.operations.bracket X Y) =
      s.operations.bracket (d X) Y + (-1 : ℂ) ^ m • s.operations.bracket X (d Y) := by
  dsimp only
  rw [← s.unary]
  exact s.operations.differential_bracket hX hY

/-- Jacobi holds up to this specific homotopy on arbitrary homogeneous inputs. -/
theorem jacobi (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y) (hZ : G.HasDegree P l Z) :
    let d := G.differential hd hG (P := signed H T P) g
    let b := s.operations.bracket
    let t := s.operations.triple
    b X (b Y Z) = b (b X Y) Z + (-1 : ℂ) ^ (m*n) • b Y (b X Z) +
      (d (t X Y Z) + t (d X) Y Z + (-1 : ℂ) ^ m • t X (d Y) Z +
        (-1 : ℂ) ^ (m+n) • t X Y (d Z)) := by
  dsimp only
  rw [← s.unary]
  exact s.operations.bracket_jacobi hX hY hZ

/-- For closed directions, the bracket is exactly the obstruction to obtaining
a heat solution for every uncorrected sum of the two infinitesimal perturbations. -/
theorem pair_iff (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y)
    (dX : G.differential hd hG (P := signed H T P) g X = 0)
    (dY : G.differential hd hG (P := signed H T P) g Y = 0) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Quantum.Change P Q)
      {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      Solution G hd hG Q (G.pairPerturb (P := P) (Q := Q) g X Y f hξ hζ)) ↔ s.operations.bracket X Y = 0 := by
  have test := G.wick_pair_iff hd hG P g s.zero hX hY 1 one_pos
  rw [and_iff_right dX, and_iff_right dY] at test
  refine Iff.trans ?_ test
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ =>
    forall_congr' fun ζ => forall_congr' fun hξ => forall_congr' fun hζ => ?_
  exact solution_iff G hd hG Q _ 1 one_pos

section Change

open Quantum (Change transport)
variable {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Change P Q)

include s in
/-- A change of parameters transports the solution without a new master equation proof. -/
theorem change : Solution G hd hG Q (transport G (P := P) (Q := Q) f g) := by
  let k := signedChange H T f
  refine solve G hd hG Q _ ?_
  refine (G.eta_natural hd hG _ _ k.alg k.ideal k.graded k.hbar g).symm.trans ?_
  rw [s.zero]
  exact Subtype.ext (map_zero (f.alg.toLinearMap.lTensor _))

set_option maxHeartbeats 600000 in
/-- Translating the vector field to the solution commutes with change of parameters. -/
theorem operations_change :
    (s.change f).operations = s.operations.over (signedChange H T f) := by
  refine HomologicalField.ext fun {W} _ _ {S} k n => ?_
  have e : transport G (Deformation.compose (signedChange H T f) k) g =
      transport G k (transport G (signedChange H T f) g) :=
    Subtype.ext ((signedChange H T f).compose_tensor k g.val)
  exact congrArg (fun x => G.eta hd hG S (x + n)) e.symm

include s in
/-- The D5 differential commutes with the change of coefficients, in both parities. -/
theorem differential_change (X : In G.odd H ⊗[ℂ] R) :
    G.differential hd hG (P := signed H T Q) (transport G (P := P) (Q := Q) f g)
        (f.alg.toLinearMap.lTensor _ X) =
      f.alg.toLinearMap.lTensor _ (G.differential hd hG (P := signed H T P) g X) := by
  rw [← (s.change f).unary, ← s.unary, s.operations_change]
  exact s.operations.differential_over (signedChange H T f) X

/-- The bracket commutes with a change of parameters, in both parities. -/
theorem bracket_change (X Y : In G.odd H ⊗[ℂ] R) :
    (s.change f).operations.bracket (f.alg.toLinearMap.lTensor _ X)
      (f.alg.toLinearMap.lTensor _ Y) = f.alg.toLinearMap.lTensor _ (s.operations.bracket X Y) := by
  rw [s.operations_change]
  exact s.operations.bracket_over (signedChange H T f) X Y

/-- The triple homotopy commutes with a change of parameters even on sums of both parities. -/
theorem triple_change (X Y Z : In G.odd H ⊗[ℂ] R) :
    (s.change f).operations.triple (f.alg.toLinearMap.lTensor _ X)
      (f.alg.toLinearMap.lTensor _ Y) (f.alg.toLinearMap.lTensor _ Z) =
      f.alg.toLinearMap.lTensor _ (s.operations.triple X Y Z) := by
  rw [s.operations_change]
  have degree {i : ℕ} {U : In G.odd H ⊗[ℂ] R} (h : G.homogeneous P (H+T+1+i) U) :
      G.HasDegree (signed H T P) i U := by
    rw [show H+T+1+i = H+T+(i+1) by omega] at h
    exact h
  induction X using PairingData.homogeneous_induction (F := G) (P := P) (H+T+1) with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | h m X hX =>
    induction Y using PairingData.homogeneous_induction (F := G) (P := P) (H+T+1) with
    | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | h n Y hY =>
      induction Z using PairingData.homogeneous_induction (F := G) (P := P) (H+T+1) with
      | add _ _ h h' => simp only [map_add, h, h']
      | h l Z hZ =>
        exact s.operations.triple_over (degree hX) (degree hY) (degree hZ) (signedChange H T f)

end Change

end Solution

end HTProof.Bulk

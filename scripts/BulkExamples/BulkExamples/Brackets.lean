module

public import BulkExamples.Holomorphic

/-!
# The Taylor operations of the same bulk solution

The zero used for heat existence supplies all the data for the algebra. The
first derivative in the Leibniz and Jacobi identities is the tangent map used
in the heat master test. All three operations use the signed loop parameter.
-/

@[expose] public section
noncomputable section
namespace BulkExamples

open HTProof.Pairing Operator
open scoped TensorProduct

/-- The vanishing of the binary bracket of two closed directions is equivalent
to the heat and master limits for every simultaneous uncorrected perturbation. -/
theorem pair_heat_iff {ι R : Type} [Ring R] [Algebra ℂ R] {H T m n : ℕ}
    {G : PairingData ι H T} {hd : 0 < H+T} {hG : G.fields.Compatible} {P : Parameters R}
    {g : G.SpaceAt P (H+T)} (s : Solution G hd hG P g)
    {X Y : In G.odd H ⊗[ℂ] R} (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y)
    (dX : s.operations.differential X = 0) (dY : s.operations.differential Y = 0) :
    (∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Quantum.Change P Q)
      {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      Heat G Q (G.pairPerturb g X Y f hξ hζ)) ↔ s.operations.bracket X Y = 0 := by
  rw [s.unary] at dX dY
  rw [← s.pair_iff hX hY dX dY]
  exact forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ =>
    forall_congr' fun ζ => forall_congr' fun hξ => forall_congr' fun hζ =>
      (HTProof.Bulk.solution_iff_heat G hd hG Q _).symm

/-- A single mixed term restores the heat and master limits over every
extension exactly when the bracket of the two cycles is a boundary. -/
theorem corrected_pair_heat_iff {ι R : Type} [Ring R] [Algebra ℂ R] {H T m n : ℕ}
    {G : PairingData ι H T} {hd : 0 < H+T} {hG : G.fields.Compatible} {P : Parameters R}
    {g : G.SpaceAt P (H+T)} (s : Solution G hd hG P g)
    {X Y : In G.odd H ⊗[ℂ] R} (hX : G.HasDegree P m X) (hY : G.HasDegree P n Y)
    (dX : s.operations.differential X = 0) (dY : s.operations.differential Y = 0) :
    (∃ Z, G.HasDegree P (m+n+1) Z ∧
      ∀ {V : Type} [Ring V] [Algebra ℂ V] {Q : Parameters V} (f : Quantum.Change P Q)
      {ξ ζ : V} (hξ : Q.IsInfinitesimal (m+1) ξ) (hζ : Q.IsInfinitesimal (n+1) ζ),
      Heat G Q (G.correctedPair g X Y Z f hξ hζ)) ↔
    s.operations.bracket X Y ∈ LinearMap.range s.operations.differential := by
  rw [s.unary] at dX dY ⊢
  rw [← s.corrected_pair_iff hX hY dX dY 1 one_pos]
  refine exists_congr fun Z => and_congr_right fun _ => ?_
  exact forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Q => forall_congr' fun f => forall_congr' fun ξ =>
    forall_congr' fun ζ => forall_congr' fun hξ => forall_congr' fun hζ =>
      (HTProof.Bulk.solution_iff_heat G hd hG Q _).symm.trans
        (HTProof.Bulk.solution_iff G hd hG Q _ 1 one_pos)

/-- In the chiral example the heat parameter ℏ becomes -ℏ in the tangent map. -/
theorem chiral_unary {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    {r : R} (hr : r ∈ P.ideal) (he : P.parity r = r) :
    (chiral.solve P hr he).operations.differential =
      chiral.G.differential chiral.consistent.pos chiral.consistent.compatible
        (P := P.withLoop (-1)) (chiral.coupling P hr he) := by
  rw [(chiral.solve P hr he).unary]
  have hs : PairingData.loopSign (2+0) = -1 := by
    norm_num [PairingData.loopSign]
  unfold signed
  rw [hs]

end BulkExamples

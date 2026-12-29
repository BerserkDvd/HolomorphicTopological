module

public import HTProof.Fields.IntrinsicVolumeBalance
public import HTProof.Fields.IntrinsicWick

/-!
# The signs of the graphs in the proof of the Ward identity with a defect

Layer F, for statement D8 of `SPEC.md`, section 7. The proof of the Ward identity uses a sign for
the amplitude of each graph `Γ` with bulk and defect vertices and a sign for its boundary terms.
They have the following property (`oriented_geometric`). If `C` is a set of vertices with
`τ(Γ[C]) = 0`, the sign of the boundary terms of `Γ` is the product of that of the boundary terms of
`Γ[C]` and that of the amplitude of `Γ(C)`, up to the signs `insertionOrientation` and
`geometricSign` for the new order of the vertices and edges.

The sign of a graph (`sign`) is a product of three factors:

* `wickPhase` depends on the order of the bulk edges and the defect edges,
* `countPhase` depends on the numbers of the defect vertices, the bulk vertices and the bulk edges,
* `bulkPhase` depends only on the numbers of the bulk vertices and the bulk edges. For every set `C`
  of vertices this factor of `Γ` is the product of those of `Γ[C]` and `Γ(C)` (`bulk_split`). It is
  chosen such that the tight graphs with bulk vertices only have the sign `1`
  (`IntrinsicPurePhase.lean`).

These are not the signs of Wick's theorem. The two are compared in `IntrinsicWickCharacters.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (F : Finset (Fin m))

/-- The number of the bulk vertices, plus one if no vertex is on the defect. -/
def reducedBulk := Dᶜ.card + if D.Nonempty then 0 else 1

/-- The exponent in `bulkPhase` for `b` bulk vertices, `x` bulk edges and the dimension `H` of the
bulk. Here `H/2` is rounded down. -/
def correctionPower (b x H : ℕ) :=
  if Even H then H/2*b + (H/2+1)*x else (H/2+1)*b + H/2*x

/-- A sign which depends only on the numbers of the bulk vertices and the bulk edges. It is `1` if
the codimension `r+s` of the defect is even. -/
def bulkPhase (h t r s : ℕ) : ℂ :=
  (-1)^((r+s)*correctionPower (reducedBulk D) Fᶜ.card (h+r+(t+s)))

/-- **The sign of a graph** with the set `D` of defect vertices and the set `F` of defect edges, for
`face = 0` that of its amplitude and for `face = 1` that of its boundary terms. -/
def sign (face h t r s : ℕ) : ℂ :=
  bulkPhase D F h t r s * countPhase D F face h t r s * wickPhase F h t r s

/-- The signs of the amplitudes in the proof of the Ward identity. -/
def volumeOrientation (h t r s : ℕ) : Orientation := fun D _ F => sign D F 0 h t r s

/-- The signs of the boundary terms in the proof of the Ward identity. -/
def faceOrientation (h t r s : ℕ) : Orientation := fun D _ F => sign D F 1 h t r s

/-- The sign is `1` or `-1`. -/
theorem sign_sq (face : ℕ) :
    sign D F face h t r s * sign D F face h t r s = 1 := by
  unfold sign
  rw [mul_mul_mul_comm,wickPhase_sq,mul_one,mul_mul_mul_comm]
  unfold bulkPhase
  rw [negOne_sq,one_mul]
  unfold countPhase
  split
  · exact negOne_sq _
  split
  · exact one_mul _
  exact negOne_sq _

/-- The number `reducedBulk` of `Γ` is the sum of those of `Γ[C]` and `Γ(C)`, up to an even
number. -/
theorem reduced_split (C : Finset (Fin n)) :
    reducedBulk (Graph.Defect.innerMarks D C) + reducedBulk (Graph.Defect.outerMarks D C) =
      reducedBulk D + 2*(if (C ∩ D).Nonempty then 0 else 1) := by
  have ho : (Graph.Defect.outerMarks D C).Nonempty ↔ D.Nonempty := Finset.image_nonempty
  simp only [reducedBulk,free_inside,free_outside,Graph.Defect.innerMarks_nonempty,
    ho]
  rw [free_total D C]
  omega

/-- The sign `bulkPhase` of `Γ` is the product of those of `Γ[C]` and `Γ(C)`. -/
theorem bulk_split (C : Finset (Fin n)) (B : Graph n m) :
    bulkPhase D F h t r s =
      bulkPhase (Graph.Defect.innerMarks D C) (innerSpecies B F C) h t r s *
      bulkPhase (Graph.Defect.outerMarks D C) (outerSpecies B F C) h t r s := by
  unfold bulkPhase correctionPower
  have aux (a b : ℕ) :
      (-1 : ℂ)^((r+s)*(a*reducedBulk D + b*Fᶜ.card)) =
        (-1)^((r+s)*(a*reducedBulk (Graph.Defect.innerMarks D C) + b*(innerSpecies B F C)ᶜ.card)) *
        (-1)^((r+s)*(a*reducedBulk (Graph.Defect.outerMarks D C) + b*(outerSpecies B F C)ᶜ.card)) := by
    rw [← pow_add,← mul_add,add_add_add_comm,← mul_add a,← mul_add b,reduced_split,
      ← bulk_total C B F]
    rw [show (r+s)*(a*(reducedBulk D+2*(if (C ∩ D).Nonempty then 0 else 1)) + b*Fᶜ.card) =
        (r+s)*(a*reducedBulk D + b*Fᶜ.card) +
        2*((r+s)*a*(if (C ∩ D).Nonempty then 0 else 1)) by ring,
      pow_add _ _ (2*_),(even_two.mul_right _).neg_one_pow,mul_one]
  split <;> exact aux _ _

/-- **The signs of `Γ[C]` and `Γ(C)`.** If `τ(Γ[C]) = 0`, the sign of the boundary terms of `Γ`
times the sign `insertionOrientation` of the contraction is the product of the sign of the boundary
terms of `Γ[C]`, the sign of the amplitude of `Γ(C)` and the sign `geometricSign` for reordering the
vertices and edges. -/
theorem oriented_geometric (D C : Finset (Fin (n+1))) (B : Graph (n+1) m)
    (F : Finset (Fin m)) (ht : Graph.Defect.Intrinsic.tau D B F C h t r s = 0) :
    sign D F 1 h t r s * insertionOrientation D B F C h t r s =
      sign (Graph.Defect.innerMarks D C) (innerSpecies B F C) 1 h t r s *
      sign (Graph.Defect.outerMarks D C) (outerSpecies B F C) 0 h t r s *
      geometricSign D C B F h t r s := by
  rw [sign,mul_assoc,edge_orientation,bulk_split D F C B,count_split D C B F ht,sign,sign]
  have hv : volumeCrossing D C B F h t r s * volumeCrossing D C B F h t r s = 1 :=
    interchange_sq _ _
  generalize volumeCrossing D C B F h t r s = v at *
  conv_rhs => rw [← one_mul (_ * geometricSign _ _ _ _ _ _ _ _),← hv]
  ring

end HTProof.Pairing.Defect.Intrinsic
end

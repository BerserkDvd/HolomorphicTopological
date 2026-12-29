module

public import HTProof.Fields.DefectOddInput
public import HTProof.Fields.IntrinsicFields
public import HTProof.Fields.Unpaired

/-!
# Couplings with an unpaired letter in every term

Layer F, for statement D8 of `SPEC.md`, section 7, in particular for D1. A letter is unpaired
(`Unpaired`) if its pairing with every letter is zero. For example it is a background field, or the
letter of a coupling which depends on the position. A presentation of a coupling is pinned if every
word contains an unpaired letter. The letters of the defect are the letters of its own fields and
the restrictions of the bulk letters (`UnpairedLine`). In a graph for pinned couplings every vertex
keeps a letter, so the test forms have compact support in the positions of all vertices.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct Operator.PairingData

namespace Defect.Intrinsic

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s d : ℕ} {P : Parameters R}

/-- A letter on the defect which is not paired: the restriction of an unpaired bulk letter, or an
unpaired letter of the defect. -/
def UnpairedLine (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) : Label ι κ r → Prop
  | .inl (i, _) => Unpaired G i
  | .inr k => Unpaired A k

/-- Every word contains an unpaired letter. -/
def Pinned {H T : ℕ} {F : PairingData ι H T} {f : F.SpaceAt P d} (B : Presentation F P d f) :
    Prop :=
  ∀ i, ∃ j, Unpaired F ((B.word i).label j)

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}

/-- In the theory on the defect the letters of the bulk fields are unpaired. -/
theorem unpaired_bulk (c : Jet ι r) : Unpaired (theory G.odd A r) (.inl c) := by
  rintro (_ | _) <;> exact ⟨rfl, rfl⟩

/-- Every word contains an unpaired letter. -/
def PinnedLine {δ : (theory G.odd A r).SpaceAt P d} (Y : Presentation (theory G.odd A r) P d δ) :
    Prop :=
  ∀ i, ∃ j, UnpairedLine G A ((Y.word i).label j)

/-- The presentation of the coupling `x + θ z` by the words of `x` and of `z` is pinned, if those of
`x` and `z` are. -/
theorem Pinned.shift {H T : ℕ} {F : PairingData ι H T} {x : F.SpaceAt P (H+T)}
    {z : F.SpaceAt P (H+T+1)} {X : Presentation F P (H+T) x} {Z : Presentation F P (H+T+1) z}
    (hX : Pinned X) (hZ : Pinned Z) : Pinned (Oriented.shift X Z) := by
  rintro (i | i)
  · exact hX i
  · exact hZ i

/-- The presentation of the coupling `x + θ z` on the defect by the words of `x` and of `z` is
pinned, if those of `x` and `z` are. -/
theorem PinnedLine.shift {x : Coupling G.odd A P r}
    {z : (theory G.odd A r).SpaceAt P (h+t+1)} {X : Presentation (theory G.odd A r) P (h+t) x}
    {Z : Presentation (theory G.odd A r) P (h+t+1) z}
    (hX : PinnedLine X) (hZ : PinnedLine Z) :
    PinnedLine (G := G) (A := A) (Oriented.shift X Z) := by
  rintro (i | i)
  · exact hX i
  · exact hZ i

end Defect.Intrinsic
end HTProof.Pairing
end

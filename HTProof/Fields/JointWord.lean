module

public import HTProof.Fields.IntrinsicLift
public import HTProof.Fields.WordFamily

/-!
# The words of the bulk and on a defect in one family

Layer F, for statements D12 and D21 of `SPEC.md`. The words of the bulk and the words on the defect
are written as words of the letters of both theories (`jointWord`), and two families of such words
as one family (`jointFamily`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic.Finite

open Operator

variable {ι κ R : Type} {h r : ℕ}

/-- The word of an index of one of the two families, as a word of the letters of both theories. -/
abbrev jointWord (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) :
    b.Index ⊕ y.Index → JetWord (ι ⊕ κ) (h+r) :=
  Sum.elim (bulkWord κ ∘ b.word) (defectWord ∘ y.word)

/-- The words of a family in the bulk and of a family on the defect, as one family of words of the
letters of both theories. -/
def jointFamily (b : Family ι (h+r) R) (y : Family (Label ι κ r) h R) :
    Family (ι ⊕ κ) (h+r) R where
  Index := b.Index ⊕ y.Index
  finite := inferInstance
  word := jointWord b y
  parity := Sum.elim b.parity y.parity
  coeff := Sum.elim b.coeff y.coeff

end HTProof.Pairing.Defect.Intrinsic.Finite
end

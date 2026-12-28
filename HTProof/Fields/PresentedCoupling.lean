module

public import HTProof.Fields.EtaField

/-!
# Finite presentations of couplings

F2. A coupling of parity `d` is a finite sum of jet words with homogeneous
coefficients in the parameter ideal. The same data present a bulk coupling
or a coupling on a defect. The names are also exported under `PairingData`
for use as `G.Presentation` and `G.presentation_exists`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing
open Operator Operator.JetWord
open scoped Classical

namespace Defect

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {P : Parameters R}

/-- A finite homogeneous word expansion of the class `g`. -/
structure Presentation (G : PairingData ι H T) (P : Parameters R) (d : ℕ) (g : G.SpaceAt P d) where
  Index : Type
  finite : Fintype Index
  word : Index → JetWord ι H
  parity : Index → ℕ
  coeff : Index → R
  degree_eq : ∀ i, (-1 : ℂ)^(degree G.odd (word i) + parity i) = (-1 : ℂ)^d
  mem : ∀ i, coeff i ∈ P.ideal
  homogeneous : ∀ i, P.parity (coeff i) = (-1 : ℂ)^parity i • coeff i
  presents : letI := finite; G.present word coeff = g.val

attribute [instance] Presentation.finite

theorem presentation_exists (G : PairingData ι H T) (P : Parameters R) (d : ℕ) (g : G.SpaceAt P d) :
    Nonempty (Presentation G P d g) := by
  obtain ⟨β,fin,X,v,c,hp,hc,ht,hx⟩ :=
    G.coupling_presentation P.parity P.ideal d P.invol P.stable g.prop
  exact ⟨⟨β,fin,X,v,c,hp,hc,ht,hx⟩⟩

namespace Presentation

/-- The empty presentation of zero. -/
def zero (G : PairingData ι H T) (P : Parameters R) : Presentation G P d 0 where
  Index := Empty
  finite := inferInstance
  word := Empty.elim
  parity := Empty.elim
  coeff := Empty.elim
  degree_eq i := i.elim
  mem i := i.elim
  homogeneous i := i.elim
  presents := by simp [PairingData.present]

/-- A presentation of an equal coupling. -/
def cast {G : PairingData ι H T} {g g' : G.SpaceAt P d} (he : g = g') (X : Presentation G P d g) :
    Presentation G P d g' where
  Index := X.Index
  finite := X.finite
  word := X.word
  parity := X.parity
  coeff := X.coeff
  degree_eq := X.degree_eq
  mem := X.mem
  homogeneous := X.homogeneous
  presents := X.presents.trans (congrArg _ he)

end Presentation

end Defect

namespace Operator.PairingData
export Defect (Presentation presentation_exists)
end Operator.PairingData

namespace Operator.PairingData.Presentation
export Defect.Presentation (mk rec Index finite word parity coeff degree_eq mem homogeneous presents zero cast)
end Operator.PairingData.Presentation

end HTProof.Pairing
end

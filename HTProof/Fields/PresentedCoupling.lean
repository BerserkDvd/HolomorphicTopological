module

public import HTProof.Fields.EtaField

/-!
# Presentations of a coupling by words

Layer F, for statement F2 of `SPEC.md`, section 4. A coupling of parity `d` is a finite sum of words
with coefficients in the ideal of the parameters. Every coefficient is even or odd, and the parities
of a word and its coefficient add up to `d`. Such a sum is a `Presentation` of the coupling, and
every coupling has one (`presentation_exists`). The same definition is used for couplings in the
bulk and on a defect.

A change of the parameters maps couplings to couplings (`PairingData.mapCoupling`).

The definitions are in the namespace `Defect`. They are also available as `PairingData.Presentation`
and `PairingData.presentation_exists`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing
open Operator Operator.JetWord TensorProduct
open scoped Classical

namespace Defect

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T d : ℕ} {P : Parameters R}

/-- **A presentation of the coupling `g` by words**: a finite family of words with homogeneous
coefficients in the ideal whose sum is `g`. -/
structure Presentation (G : PairingData ι H T) (P : Parameters R) (d : ℕ) (g : G.SpaceAt P d) where
  /-- The finite set which numbers the words. -/
  Index : Type
  /-- The set of the words is finite. -/
  finite : Fintype Index
  /-- The words. -/
  word : Index → JetWord ι H
  /-- The parities of the coefficients. -/
  parity : Index → ℕ
  /-- The coefficients of the words. -/
  coeff : Index → R
  /-- The parities of a word and its coefficient add up to that of `d`. -/
  degree_eq : ∀ i, (-1 : ℂ)^(degree G.odd (word i) + parity i) = (-1 : ℂ)^d
  /-- The coefficients are in the ideal of the parameters. -/
  mem : ∀ i, coeff i ∈ P.ideal
  /-- A coefficient is even or odd according to `parity`. -/
  homogeneous : ∀ i, P.parity (coeff i) = (-1 : ℂ)^parity i • coeff i
  /-- The sum of the words with their coefficients is the coupling. -/
  presents : letI := finite; G.present word coeff = g.val

attribute [instance] Presentation.finite

/-- **Every coupling has a presentation by words.** -/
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

/-! ### Changes of the parameters -/

namespace Operator.PairingData

variable {ι R S β : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {H T d : ℕ}
  (G : PairingData ι H T) (P : Parameters R) (Q : Parameters S) (φ : R →ₐ[ℂ] S)

/-- A homomorphism of the parameters maps a sum of words with coefficients to the sum of the same
words with the images of the coefficients. -/
theorem present_map [Fintype β] (X : β → JetWord ι H) (c : β → R) :
    φ.toLinearMap.lTensor _ (G.present X c) = G.present X (φ ∘ c) := by
  simp only [present,map_sum,LinearMap.lTensor_tmul]
  rfl

/-- **The image of a coupling under a change of the parameters**, that is, under a homomorphism
which is compatible with the ideals and the parities. -/
def mapCoupling (hi : ∀ x ∈ P.ideal, φ x ∈ Q.ideal)
    (ht : ∀ x, Q.parity (φ x) = φ (P.parity x)) (g : G.SpaceAt P d) : G.SpaceAt Q d :=
  ⟨φ.toLinearMap.lTensor _ g.val,by
    obtain ⟨β,_,X,v,c,hp,hc,hv,he⟩ :=
      G.coupling_presentation P.parity P.ideal d P.invol P.stable g.prop
    rw [← he,present_map]
    refine G.presented_mem Q.parity Q.ideal d ⟨β,inferInstance,X,v,φ ∘ c,hp,
      fun i => hi _ (hc i),?_,rfl⟩
    intro i
    rw [Function.comp_apply,ht,hv,map_smul]⟩

end Operator.PairingData

end HTProof.Pairing
end

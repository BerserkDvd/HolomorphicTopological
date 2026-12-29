module

public import HTProof.Fields.OddShift
public import HTProof.Fields.PresentedCoupling
public import HTProof.Fields.QuantumOddSum

/-!
# Families of words with coefficients

Layer F, for statement D12 of `SPEC.md`. A finite family of words with coefficients (`Family`)
presents an interaction with coefficients in the parameters (`Family.value`). If every word has the
total parity `d` with its coefficient and all coefficients are in the nilpotent ideal of the
parameters, this is a presentation of a small coupling (`Family.presentation`). In general the
coefficients are arbitrary. In a term of a sum over graphs they occur only in one factor, so these
sums are defined for all families.

The words of `f` and of `z` present the coupling `f + θ z` over the parameters with one more odd
parameter `θ` (`Family.shift`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord TensorProduct OddExtension
open Quantum (Change)
open scoped Classical

/-- **A finite family of words** with coefficients, and the parities of the coefficients. -/
structure Family (ν : Type) (H : ℕ) (R : Type) where
  Index : Type
  finite : Fintype Index
  word : Index → JetWord ν H
  parity : Index → ℕ
  coeff : Index → R

attribute [instance] Family.finite

namespace Family

section Words

variable {ν R V : Type} {H : ℕ}

/-- The same words with the images of the coefficients under a map. -/
def map (f : Family ν H R) (u : R → V) : Family ν H V :=
  ⟨f.Index, f.finite, f.word, f.parity, u ∘ f.coeff⟩

/-- Two families together. -/
def add (f z : Family ν H R) : Family ν H R where
  Index := f.Index ⊕ z.Index
  finite := inferInstance
  word := Sum.elim f.word z.word
  parity := Sum.elim f.parity z.parity
  coeff := Sum.elim f.coeff z.coeff

end Words

variable {ν R V : Type} {H T d : ℕ} [Ring R] [Algebra ℂ R] [Ring V] [Algebra ℂ V]
  {F : PairingData ν H T} {P : Parameters R} {Q : Parameters V} {f z : Family ν H R}

variable (F) in
/-- The interaction with coefficients which the family presents. -/
def value (f : Family ν H R) : In F.odd H ⊗[ℂ] R := F.present f.word f.coeff

/-- The family of a presentation. -/
def ofPresentation {g : F.SpaceAt P d} (B : F.Presentation P d g) : Family ν H R :=
  ⟨B.Index, B.finite, B.word, B.parity, B.coeff⟩

variable (F P) in
/-- The family `f + θ z` over the parameters with one more odd parameter `θ`. -/
def shift (f z : Family ν H R) : Family ν H (Ext P.parity) where
  Index := f.Index ⊕ z.Index
  finite := inferInstance
  word := Sum.elim f.word z.word
  parity := PairingData.shiftedDegree f.parity z.parity
  coeff := F.extendCoeff P f.coeff z.word z.coeff

/-- Every word has the total parity `d`, together with its coefficient. -/
def Homogeneous (F : PairingData ν H T) (P : Parameters R) (d : ℕ) (f : Family ν H R) : Prop :=
  ∀ i, (-1 : ℂ)^(degree F.odd (f.word i) + f.parity i) = (-1 : ℂ)^d ∧
    P.parity (f.coeff i) = (-1 : ℂ)^f.parity i • f.coeff i

variable (P) in
/-- The coefficients are in the ideal of the parameters. -/
def Small (f : Family ν H R) : Prop := ∀ i, f.coeff i ∈ P.ideal

theorem value_add (f z : Family ν H R) : (f.add z).value F = f.value F + z.value F :=
  Fintype.sum_sum_type _

/-- The value of a family commutes with linear maps of the coefficients. -/
theorem value_map (f : Family ν H R) (u : R →ₗ[ℂ] V) :
    (f.map u).value F = u.lTensor _ (f.value F) := by
  simp only [value, PairingData.present, map_sum, LinearMap.lTensor_tmul]
  rfl

theorem value_shift (f z : Family ν H R) : (shift F P f z).value F =
    (base P.parity).toLinearMap.lTensor _ (f.value F) + F.moveTheta P (z.value F) :=
  F.present_extend P f.word f.coeff z.word z.coeff

theorem Homogeneous.add (hf : f.Homogeneous F P d) (hz : z.Homogeneous F P d) :
    (f.add z).Homogeneous F P d :=
  Sum.forall.mpr ⟨hf, hz⟩

theorem Homogeneous.map (hf : f.Homogeneous F P d) (u : Change P Q) :
    (f.map u.alg).Homogeneous F Q d :=
  fun i => ⟨(hf i).1, (u.graded _).trans ((congrArg u.alg (hf i).2).trans (map_smul u.alg _ _))⟩

theorem Homogeneous.shift (hf : f.Homogeneous F P (H+T)) (hz : z.Homogeneous F P (H+T+1)) :
    (shift F P f z).Homogeneous F P.extend (H+T) := fun i =>
  ⟨F.shift_parity f.word f.parity z.word z.parity (fun j => (hf j).1) (fun j => (hz j).1) i,
    F.extendCoeff_eigen P f.parity f.coeff z.word z.parity z.coeff (fun j => (hf j).2)
      (fun j => (hz j).2) i⟩

theorem homogeneous_presentation {g : F.SpaceAt P d} (B : F.Presentation P d g) :
    (ofPresentation B).Homogeneous F P d :=
  fun i => ⟨B.degree_eq i, B.homogeneous i⟩

theorem small_presentation {g : F.SpaceAt P d} (B : F.Presentation P d g) :
    (ofPresentation B).Small P := B.mem

/-- The value of a homogeneous family with coefficients in the ideal is a small coupling. -/
theorem value_mem (h1 : f.Homogeneous F P d) (h2 : f.Small P) :
    f.value F ∈ couplings P.parity F.odd H P.ideal d :=
  F.presented_mem P.parity P.ideal d ⟨f.Index, f.finite, f.word, f.parity, f.coeff,
    fun i => (h1 i).1, h2, fun i => (h1 i).2, rfl⟩

/-- **A homogeneous family with coefficients in the ideal as a presentation** of a small
coupling. -/
def presentation (h1 : f.Homogeneous F P d) (h2 : f.Small P) {g : F.SpaceAt P d}
    (h3 : f.value F = g.val) : F.Presentation P d g :=
  ⟨f.Index, f.finite, f.word, f.parity, f.coeff, fun i => (h1 i).1, h2, fun i => (h1 i).2, h3⟩

end Family
end HTProof.Pairing
end

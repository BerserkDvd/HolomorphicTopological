module

public import HTProof.Fields.FiniteCoupling
public import HTProof.Fields.Wall.StepPresentations

/-!
# Couplings on a defect which contain only some of the fields of the bulk

Layer F, for statements D13 and D21 of `SPEC.md`. Let `S` be a set of fields of the bulk, for
example the fields `X^a` of a theory in which they are paired with their momenta. A coupling `δ` on
the defect contains only fields of the defect and restrictions of fields from `S` if it is given by
such words (`LettersFrom`). It can have a finite part as in statement D12. Such couplings can be
added (`LettersFrom.add`).

A small coupling is of this kind if it is a sum of such words with small coefficients
(`lettersFrom_small`), for example a density `E` in these letters with a small coefficient
(`lettersFrom_density`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator TensorProduct Koszul Operator.PairingData JetWord
open scoped Classical

namespace Wall

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R}

/-- The words whose letters are all from `S`. -/
def wordsFrom {ν : Type} (S : Set ν) (H : ℕ) : Set (JetWord ν H) := {x | ∀ a, x.label a ∈ S}

/-- The words with at most one letter which is not from `S`. -/
def wordsNear {ν : Type} (S : Set ν) (H : ℕ) : Set (JetWord ν H) :=
  {x | ∀ a c, x.label a ∉ S → x.label c ∉ S → a = c}

/-- If a density `W` is a sum of words with the property `C`, so is the coupling `W ⊗ x`. -/
theorem density_mem {ν : Type} {H T k : ℕ} (F : PairingData ν H T) {W : Alg F.odd H}
    {C : (n : ℕ) → (Fin n → ν) → Prop} (hW : Homogeneous F.odd k W) (hC : W ∈ wordSpan F.odd C)
    {x : R} (hx : x ∈ P.ideal) :
    F.localClass W ⊗ₜ[ℂ] x ∈ smallSpan F P {x | C x.len x.label} := by
  obtain ⟨w, rfl⟩ := exists_words F.odd hC hW
  rw [← F.present_input w x]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, w.good i.val, _,
    (P.ideal.restrictScalars ℂ).smul_mem (w.coeff i.val) hx, rfl⟩

end Wall

variable {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ} {P : Parameters R}
  {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {S : Set ι}

/-- **The coupling `δ` on the defect contains only fields of the defect and restrictions of fields
of the bulk from the set `S`**, also with derivatives normal to the defect: it is given by such
words. -/
def LettersFrom (S : Set ι) (δ : FiniteCoupling G A P) : Prop :=
  ∃ y, Presents G A P y δ.val ∧ ∀ k a c, (y.word k).label a = .inl c → c.1 ∈ S

/-- The sum of two such couplings. -/
theorem LettersFrom.add {δ δ' : FiniteCoupling G A P} (h1 : LettersFrom S δ)
    (h2 : LettersFrom S δ') : LettersFrom S (δ.add δ') := by
  obtain ⟨y, hy, hy'⟩ := h1
  obtain ⟨z, hz, hz'⟩ := h2
  exact ⟨y.add z, hy.add hz, Sum.forall.mpr ⟨hy', hz'⟩⟩

/-- The condition on the letters for a small coupling. -/
theorem lettersFrom_small {δ : Coupling G.odd A P r}
    (hδ : δ.val ∈ smallSpan (theory G.odd A r) P {x | ∀ a c, x.label a = .inl c → c.1 ∈ S}) :
    LettersFrom S (.ofSmall δ : FiniteCoupling G A P) := by
  obtain ⟨b, k0, m0, s0, v0⟩ := exists_family (theory G.odd A r) P δ.prop hδ
  exact ⟨b, .ofPresentation (Family.presentation m0 s0 v0), fun k => k0 k⟩

/-- A density `E` on the defect in such letters, with a small coefficient `y`. -/
theorem lettersFrom_density {E : Alg (theory G.odd A r).odd h}
    (hE : Homogeneous (theory G.odd A r).odd (h+t) E) (h0 : E ∈ wordSpan (theory G.odd A r).odd
      fun n a => ∀ (i : Fin n) c, a i = .inl c → c.1 ∈ S) {y : R} (hy : y ∈ P.ideal)
    (hy' : P.parity y = y) : LettersFrom S (.ofSmall ((theory G.odd A r).coupling P hE hy hy') :
      FiniteCoupling G A P) :=
  lettersFrom_small (Wall.density_mem _ hE h0 hy)

end HTProof.Pairing.Defect.Intrinsic
end

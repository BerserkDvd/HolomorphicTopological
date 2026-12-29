module

public import HTProof.Fields.ConnectedExpansion

/-!
# External fields which are not paired

Layer F, for statement D8 of `SPEC.md`, section 7. External fields, called sources, are added to the
fields of a theory `G`. They are not paired with any field (`PairingData.withSources`). They have a
parity and holomorphic derivatives like all fields. In a graph the letters of the sources are not
contracted.

* `TestField.joinSources` is the test field for the larger theory which is given by a test field of
  `G` and one for the sources, and `TestField.bulkPart` is the part for the fields of `G`.
* `JetWord.sourceWord` is a word of `G` with a source in front of it.
* `source_unpaired`: in every matching with a contribution the letters of the sources are unpaired.
* `bulk_expansion`: for interactions without sources the sum over the graphs is that of `G`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Graph Koszul TensorProduct
open scoped Classical
set_option maxHeartbeats 900000

variable {ι κ σ J R β : Type} {H T k n : ℕ} [LinearOrder σ]
  (G : PairingData ι H T) (s : κ → Bool)

namespace TestField

/-- The test field for the fields of the theory and the sources, given by a test field for each of
them. -/
def joinSources {o : ι → Bool} {s : κ → Bool}
    (φ : TestField o H T σ J) (α : TestField s H T σ J) :
    TestField (Sum.elim o s) H T σ J where
  fn := Sum.elim φ.fn α.fn
  forms := Sum.elim φ.forms α.forms
  params := Sum.elim φ.params α.params
  smooth a := by cases a with
    | inl i => exact φ.smooth i
    | inr i => exact α.smooth i
  compact a := by cases a with
    | inl i => exact φ.compact i
    | inr i => exact α.compact i
  parity a := by cases a with
    | inl i => exact φ.parity i
    | inr i => exact α.parity i

/-- The part of a test field for the fields of the theory without the sources. -/
def bulkPart {o : ι → Bool} {s : κ → Bool} (ψ : TestField (Sum.elim o s) H T σ J) :
    TestField o H T σ J where
  fn i := ψ.fn (.inl i)
  forms i := ψ.forms (.inl i)
  params i := ψ.params (.inl i)
  smooth i := ψ.smooth (.inl i)
  compact i := ψ.compact (.inl i)
  parity i := ψ.parity (.inl i)

end TestField

namespace Operator.JetWord

/-- A word in the fields of the theory as a word in the larger set of fields. -/
def bulkWord (κ : Type) (x : JetWord ι H) : JetWord (ι ⊕ κ) H :=
  ⟨x.len,x.pos,Sum.inl ∘ x.label,x.jet⟩

/-- The word `x` with the source `b` in front of it, without derivatives of the source. -/
def sourceWord (b : κ) (x : JetWord ι H) : JetWord (ι ⊕ κ) H :=
  ⟨x.len+1,Nat.succ_pos _,Fin.cons (.inr b) (Sum.inl ∘ x.label),Fin.cons 1 x.jet⟩

end Operator.JetWord

namespace Operator.PairingData

/-- **The theory `G` with sources**: additional fields with the parities `s` which are not paired
with any field. -/
def withSources : PairingData (ι ⊕ κ) H T where
  odd := Sum.elim G.odd s
  pair i j := match i,j with
    | .inl a,.inl b => G.pair a b
    | _,_ => 0
  parity i j := by
    cases i <;> cases j
    · exact G.parity _ _
    all_goals exact fun h => (h rfl).elim

/-- The propagator of the theory with sources is graded symmetric, if that of `G` is. -/
theorem sources_compatible (hg : G.fields.Compatible) : (G.withSources s).fields.Compatible := by
  intro i j
  cases i <;> cases j
  · exact hg _ _
  all_goals exact (mul_zero _).symm

/-- If the Wick factor of a matching is not zero, the letters of the sources are unpaired. -/
theorem source_unpaired (a : Fin k → ι ⊕ κ) {w : Fin k → Fin (n+1)}
    (p : Matching w) (i : Fin k) (b : κ) (hi : a i = .inr b)
    (hp : wickFactor (oddPlaces (G.withSources s).odd a)
      ((G.withSources s).fields.coeff a) p ≠ 0) : i ∈ unused p := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e he h => hp ?_⟩
  rw [wickFactor,Finset.prod_eq_zero he,mul_zero]
  rw [Fields.coeff,ite_eq_right (p.prop.ordered e he).ne]
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · rw [hi]; cases a (ofLex e).2 <;> rfl
  · rw [hi]; cases a (ofLex e).1 <;> rfl

variable [Ring R] [Algebra ℂ R] [Fintype σ] [Fintype J]
  (ψ : TestField (G.withSources s).odd H T σ J) (h : R)

/-- The contribution of a matching for words without sources is the same as in the theory `G`. -/
theorem bulk_connectedTerm (x : Fin (n+1) → JetWord ι H)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    (G.withSources s).connectedTerm ψ h (bulkWord κ ∘ x) t r p =
      G.connectedTerm (TestField.bulkPart (o := G.odd) (s := s) ψ) h x t r p := by
  rfl

/-- **For words without sources the sum over the graphs is that of the theory `G`.** -/
theorem bulk_expansion [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ) :
    (G.withSources s).expansion ψ h (bulkWord κ ∘ X) v c b =
      G.expansion (TestField.bulkPart (o := G.odd) (s := s) ψ) h X v c b := by
  rfl

end Operator.PairingData
end HTProof.Pairing
end

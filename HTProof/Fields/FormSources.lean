module

public import HTProof.Fields.ConnectedExpansion

/-!
# D2 with external form fields

An external field carries arbitrary holomorphic jets and has no
propagator. Its parity includes the form degree and any auxiliary
odd parameters. The field stays in the test even when every
dynamical letter is contracted. The expansion of a bulk interaction
is unchanged, down to the formal sum of test integrals.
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

def bulkWord (κ : Type) (x : JetWord ι H) : JetWord (ι ⊕ κ) H :=
  ⟨x.len,x.pos,Sum.inl ∘ x.label,x.jet⟩

/-- Put the source before the ordered operator, so its exterior
factor is on the left. Polynomial 1 means no source derivatives. -/
def sourceWord (b : κ) (x : JetWord ι H) : JetWord (ι ⊕ κ) H :=
  ⟨x.len+1,Nat.succ_pos _,Fin.cons (.inr b) (Sum.inl ∘ x.label),Fin.cons 1 x.jet⟩

end Operator.JetWord

namespace Operator.PairingData

def withSources : PairingData (ι ⊕ κ) H T where
  odd := Sum.elim G.odd s
  pair i j := match i,j with
    | .inl a,.inl b => G.pair a b
    | _,_ => 0
  parity i j := by
    cases i <;> cases j
    · exact G.parity _ _
    all_goals exact fun h => (h rfl).elim

theorem sources_compatible (hg : G.fields.Compatible) : (G.withSources s).fields.Compatible := by
  intro i j
  cases i <;> cases j
  · exact hg _ _
  all_goals exact (mul_zero _).symm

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

theorem bulk_connectedTerm (x : Fin (n+1) → JetWord ι H)
    (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) (p : Matching (JetWord.owner x)) :
    (G.withSources s).connectedTerm ψ h (bulkWord κ ∘ x) t r p =
      G.connectedTerm (TestField.bulkPart (o := G.odd) (s := s) ψ) h x t r p := by
  rfl

theorem bulk_expansion [Fintype β] (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ) :
    (G.withSources s).expansion ψ h (bulkWord κ ∘ X) v c b =
      G.expansion (TestField.bulkPart (o := G.odd) (s := s) ψ) h X v c b := by
  rfl

end Operator.PairingData
end HTProof.Pairing
end

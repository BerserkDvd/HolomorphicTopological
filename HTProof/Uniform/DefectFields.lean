module

public import HTProof.Fields.JointWord
public import HTProof.Uniform.Bracket

/-!
# Matrices in the bulk and on a defect

Layer F, for statement M6 of `SPEC.md`, section 8. Let the fields `φ_i` of the bulk and the fields `ψ_k` of a defect
`Y` be matrices, with types of indices as in the bulk. The letters on `Y` are the fields of the bulk with their normal
derivatives, and the fields of `Y`. A normal derivative of `φ_i` has the types of `φ_i` (`defectTypes`).

For a finite set of indices the theory on `Y` of the matrix entries contains the entries of the matrices of these
letters (`Names.defect`), with the pairing of the trace (`Names.defect_respects`). In a graph with vertices of both
kinds all words are written in the letters of the bulk and of `Y` together (`Types.sum`, `Names.joint`). A product of
closed words of the bulk or on `Y` is again a product of closed words in these letters (`bulkTrace`, `defectTrace`),
and this is compatible with the choice of the indices (`bulkTrace_entry`, `defectTrace_entry`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Defect.Intrinsic
open Strings.Lines (Typed)
open scoped Classical

variable {ι κ C I : Type} {h t r s : ℕ}

/-- The types of two sets of fields together. -/
def _root_.HTProof.Strings.Types.sum (q : Types ι C) (q' : Types κ C) : Types (ι ⊕ κ) C :=
  ⟨Sum.elim q.src q'.src, Sum.elim q.tgt q'.tgt⟩

/-- **The types of the letters on the defect.** The normal derivatives of `φ_i` have the types of `φ_i`. -/
def defectTypes (q : Types ι C) (q' : Types κ C) (r : ℕ) : Types (Label ι κ r) C :=
  ⟨Sum.elim (fun j => q.src j.1) q'.src, Sum.elim (fun j => q.tgt j.1) q'.tgt⟩

variable {q : Types ι C} {q' : Types κ C} {τ : I → C}

/-! ## The entries of the matrices -/

/-- An entry of the matrices of both kinds. -/
def splitEntry : Entry (q.sum q') τ → Entry q τ ⊕ Entry q' τ
  | ⟨(.inl i, p, p'), h⟩ => .inl ⟨(i, p, p'), h⟩
  | ⟨(.inr k, p, p'), h⟩ => .inr ⟨(k, p, p'), h⟩

/-- An entry of the matrix of a letter on the defect: the entry of a normal derivative is the normal derivative of the
entry. -/
def labelEntry : Entry (defectTypes q q' r) τ → Label (Entry q τ) (Entry q' τ) r
  | ⟨(.inl (i, b), p, p'), h⟩ => .inl (⟨(i, p, p'), h⟩, b)
  | ⟨(.inr k, p, p'), h⟩ => .inr ⟨(k, p, p'), h⟩

theorem splitEntry_injective : Function.Injective (splitEntry (q := q) (q' := q') (τ := τ)) := by
  rintro ⟨⟨i | i, p, p'⟩, h⟩ ⟨⟨j | j, r, r'⟩, h'⟩ he
  · cases Subtype.ext_iff.mp (Sum.inl_injective he)
    rfl
  · cases he
  · cases he
  · cases Subtype.ext_iff.mp (Sum.inr_injective he)
    rfl

theorem labelEntry_injective : Function.Injective (labelEntry (q := q) (q' := q') (τ := τ) (r := r)) := by
  rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ ⟨⟨⟨j, b'⟩ | j, r, r'⟩, h'⟩ he
  · have h1 := Sum.inl_injective he
    cases Subtype.ext_iff.mp (congrArg Prod.fst h1)
    cases congrArg Prod.snd h1
    rfl
  · cases he
  · cases he
  · cases Subtype.ext_iff.mp (Sum.inr_injective he)
    rfl

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)

/-- **The names of the entries of both kinds** in graphs with vertices in the bulk and on the defect. -/
def Names.joint : Names (q.sum q') τ (Sum.elim G.odd A.odd)
    (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) where
  name := splitEntry
  injective := splitEntry_injective
  odd_eq := by
    rintro ⟨⟨i | i, p, p'⟩, h⟩ <;> rfl

/-- **The names of the entries on the defect**: the theory on the defect of the matrix entries contains the entries of
the letters on the defect. -/
def Names.defect : Names (defectTypes q q' r) τ (theory G.odd A r).odd
    (theory (G.matrices q τ).odd (A.matrices q' τ) r).odd where
  name := labelEntry
  injective := labelEntry_injective
  odd_eq := by
    rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ <;> rfl

/-- The pairing on the defect is that of the trace of a product of two matrices. The fields of the bulk are not
paired. -/
theorem Names.defect_respects : (Names.defect (q := q) (q' := q') (τ := τ) (r := r) G A).Respects := by
  rintro ⟨⟨⟨i, b⟩ | i, p, p'⟩, h⟩ ⟨⟨⟨j, b'⟩ | j, r, r'⟩, h'⟩
  · exact (ite_self (0 : ℂ)).symm
  · exact (ite_self (0 : ℂ)).symm
  · exact (ite_self (0 : ℂ)).symm
  · rfl

variable {G A}

/-- Only letters with opposite types are paired on the defect. -/
theorem opposite_theory (hq : Opposite q' A) : Opposite (defectTypes q q' r) (theory G.odd A r) := by
  rintro (i | i) (j | j) h
  exacts [(h rfl).elim, (h rfl).elim, (h rfl).elim, hq i j h]

/-! ## The words -/

/-- A product of closed words of the bulk in the letters of both kinds. -/
def bulkTrace (κ : Type) (q' : Types κ C) (X : TraceWord q (h+r)) : TraceWord (q.sum q') (h+r) where
  toJetWord := bulkWord κ X.toJetWord
  next := X.next
  closed := X.closed

/-- A letter on the defect and its field have the same types. -/
theorem asJet_types (l : Label ι κ r) : (q.sum q').src (asJet l).1 = (defectTypes q q' r).src l ∧
    (q.sum q').tgt (asJet l).1 = (defectTypes q q' r).tgt l := by
  rcases l with ⟨i, b⟩ | i <;> exact ⟨rfl, rfl⟩

/-- **A product of closed words on the defect** in the letters of both kinds. The normal derivatives of the letters are
part of their polynomials in the derivatives. -/
def defectTrace (X : TraceWord (defectTypes q q' r) h) : TraceWord (q.sum q') (h+r) where
  toJetWord := defectWord X.toJetWord
  next := X.next
  closed s := (asJet_types (X.label s)).2.trans ((X.closed s).trans (asJet_types (X.label (X.next s))).1.symm)

/-- The indices for the letters of a product of words on the defect. -/
def defectIndices (X : TraceWord (defectTypes q q' r) h) :
    Typed τ ((q.sum q').src ∘ (defectTrace X).label) ≃ Typed τ ((defectTypes q q' r).src ∘ X.label) :=
  Equiv.subtypeEquivRight fun p => forall_congr' fun s =>
    (show _ = (q.sum q').src (asJet (X.label s)).1 ↔ _ by rw [(asJet_types (X.label s)).1]; rfl)

/-- The words in the entries of the matrices, for a product of words of the bulk. -/
theorem bulkTrace_entry (X : TraceWord q (h+r)) (p : Typed τ (q.src ∘ X.label)) :
    bulkWord (Entry q' τ) (X.entry (Names.self G) p) =
      (bulkTrace κ q' X).entry (Names.joint (q' := q') G A) p := rfl

/-- The words in the entries of the matrices, for a product of words on the defect. -/
theorem defectTrace_entry (X : TraceWord (defectTypes q q' r) h)
    (p : Typed τ ((q.sum q').src ∘ (defectTrace X).label)) :
    defectWord (X.entry (Names.defect G A) (defectIndices X p)) = (defectTrace X).entry (Names.joint G A) p := by
  have h1 (l : Label ι κ r) (a a' : I) (h1 h2) : asJet (labelEntry (q := q) (q' := q') (τ := τ) ⟨(l, a, a'), h1⟩) =
      (splitEntry ⟨((asJet l).1, a, a'), h2⟩, (asJet l).2) := by
    rcases l with ⟨i, b⟩ | i <;> rfl
  have h2 (s : Fin X.len) := h1 (X.label s) (p.1 s) (p.1 (X.next s)) ((entries X.closed (defectIndices X p) s).2)
    ((entries (defectTrace X).closed p s).2)
  have h3 {a a' : Fin X.len → Entry q τ ⊕ Entry q' τ} {z z' : Fin X.len → MvPolynomial (Fin (h+r)) ℂ} (ha : a = a')
      (hz : z = z') : (⟨X.len, X.pos, a, z⟩ : JetWord _ _) = ⟨X.len, X.pos, a', z'⟩ := by rw [ha, hz]
  refine h3 (funext fun s => congrArg Prod.fst (h2 s)) (funext fun s => ?_)
  exact congrArg (fun b : Fin r → ℕ => MvPolynomial.rename (Fin.castAdd r) (X.jet s) *
    ∏ a, MvPolynomial.X (Fin.natAdd h a) ^ b a) (congrArg Prod.snd (h2 s))

/-! ## Two families together -/

variable {S R : Type}

/-- The products of words of the bulk and on the defect as one family in the letters of both kinds. -/
def jointTraces (f : TraceFamily q (h+r) S) (f' : TraceFamily (defectTypes q q' r) h S) :
    TraceFamily (q.sum q') (h+r) S where
  Index := f.Index ⊕ f'.Index
  finite := inferInstance
  word := Sum.elim (fun i => bulkTrace κ q' (f.word i)) fun i => defectTrace (f'.word i)
  parity := Sum.elim f.parity f'.parity
  coeff := Sum.elim f.coeff f'.coeff

variable [Ring R] [Algebra ℂ R] [Fintype I] (f : TraceFamily q (h+r) (Coeff C R))
  (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (P : Parameters R)

variable (G A) in
/-- The words in the entries of the matrices for both families together: a product of words with a choice of indices
is a product of words of the bulk or on the defect with a choice of indices. -/
def jointIndex : ((jointTraces f f').expand (Names.joint (τ := τ) G A) P).Index ≃
    (f.expand (Names.self (τ := τ) G) P).Index ⊕ (f'.expand (Names.defect (τ := τ) G A) P).Index where
  toFun
    | ⟨.inl i, p⟩ => .inl ⟨i, p⟩
    | ⟨.inr i, p⟩ => .inr ⟨i, defectIndices (f'.word i) p⟩
  invFun
    | .inl ⟨i, p⟩ => ⟨.inl i, p⟩
    | .inr ⟨i, p⟩ => ⟨.inr i, (defectIndices (f'.word i)).symm p⟩
  left_inv := by
    rintro ⟨i | i, p⟩
    · rfl
    · exact congrArg (Sigma.mk (Sum.inr i)) ((defectIndices (f'.word i)).symm_apply_apply p)
  right_inv := by
    rintro (⟨i, p⟩ | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) ((defectIndices (f'.word i)).apply_symm_apply p))

/-- The family of the words of both kinds in the entries of the matrices, with given coefficients. -/
theorem jointFamily_with (b : f.Index → R) (b' : f'.Index → R)
    (x : ((jointTraces f f').expand (Names.joint (τ := τ) G A) P).Index) :
    let y := Finite.jointFamily (f.expandWith (Names.self (τ := τ) G) b) (f'.expandWith (Names.defect (τ := τ) G A) b')
    let z := (jointTraces f f').expandWith (Names.joint (τ := τ) G A) (Sum.elim b b')
    y.word (jointIndex G A f f' P x) = z.word x ∧ y.parity (jointIndex G A f f' P x) = z.parity x ∧
      y.coeff (jointIndex G A f f' P x) = z.coeff x := by
  obtain ⟨i | i, p⟩ := x
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨defectTrace_entry (f'.word i) p, rfl, rfl⟩

/-- The family of the words of both kinds in the entries of the matrices. -/
theorem jointFamily_index (x : ((jointTraces f f').expand (Names.joint (τ := τ) G A) P).Index) :
    let y := Finite.jointFamily (f.expand (Names.self (τ := τ) G) P) (f'.expand (Names.defect (τ := τ) G A) P)
    let z := (jointTraces f f').expand (Names.joint (τ := τ) G A) P
    y.word (jointIndex G A f f' P x) = z.word x ∧ y.parity (jointIndex G A f f' P x) = z.parity x ∧
      y.coeff (jointIndex G A f f' P x) = z.coeff x := by
  obtain ⟨i | i, p⟩ := x
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨defectTrace_entry (f'.word i) p, rfl, rfl⟩

theorem jointIndex_kind (x : ((jointTraces f f').expand (Names.joint (τ := τ) G A) P).Index) :
    (jointIndex G A f f' P x).isRight = x.1.isRight := by
  obtain ⟨i | i, p⟩ := x <;> rfl

end HTProof.Uniform
end

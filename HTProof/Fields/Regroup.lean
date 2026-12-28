module

public import HTProof.Fields.OperatorBracket
public import HTProof.Fields.ReindexWick
public import HTProof.Fields.WickSymmetry
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Regrouping an interleaved list into the words at the vertices

Layer F, statements F1 and F2. After a block is contracted the
surviving letters at the marked vertex need not be consecutive.
Sorting the letters by their owners preserves the order inside
each vertex. With the symmetry of the field pairing from section
4.1 the sorted bracket evaluates to the original Wick sum.
-/

@[expose] public section

noncomputable section

namespace HTProof.Pairing

open Koszul MvPolynomial

variable {l n H T : ℕ} {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  {ι A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}

theorem sort_stable (w : Fin l → Fin (n+1)) (i j) (he : w i = w j) (hij : i < j) :
    (Tuple.sort w).symm i < (Tuple.sort w).symm j := by
  rw [← (Tuple.graphEquiv₂ w).lt_iff_lt, Tuple.graphEquiv₂_apply, Tuple.graphEquiv₂_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change toLex (w i,i) < toLex (w j,j)
  rw [he]
  exact Prod.Lex.right _ hij

namespace Fields

variable (F : Fields d T ι) (a : Fin l → ι)

/-- The full propagator is graded symmetric. Its spacetime factor
has reversal sign `(-1)^(H+T)`. -/
def Compatible : Prop :=
  ∀ i j, F.pair j i = (-1 : ℂ)^(H+T) * Operator.exchange F.odd i j * F.pair i j

theorem transports (hF : F.Compatible) (π : Equiv.Perm (Fin l)) :
    Transports π (oddPlaces F.odd a) (H+T) (F.coeff a) (F.coeff (a ∘ π.symm)) := by
  intro e he
  rw [carry_ordered he, ends, letterSign_pair _ _ he]
  by_cases h : π (ofLex e).2 < π (ofLex e).1
  · simp [coeff,h,he.ne,he.ne',oddPlaces, hF (a (ofLex e).1) (a (ofLex e).2),
      Operator.exchange]
  · simp [coeff,h]

theorem reindex (hF : F.Compatible) (h : Reindex w w' π) (hd : 0 < H+T)
    (hbar : A) (P : Jets (Fin l) H) :
    F.evaluate w' hbar (Finsupp.single (a ∘ π.symm) (rename (Prod.map π id) P)) =
      withinSign (oddPlaces F.odd a) w π • F.evaluate w hbar (Finsupp.single a P) := by
  rw [evaluate_word, evaluate_word, oddPlaces_move]
  exact wickBracket_reindex h hd (F.pair_parity a) (F.transports a hF π)
    (F.super_letters a) (by simp [letters]) hbar P

theorem regroup (hF : F.Compatible) (w : Fin l → Fin (n+1)) (hd : 0 < H+T)
    (hbar : A) (P : Jets (Fin l) H) :
    F.evaluate (w ∘ Tuple.sort w) hbar
      (Finsupp.single (a ∘ Tuple.sort w) (rename (Prod.map (Tuple.sort w).symm id) P)) =
    F.evaluate w hbar (Finsupp.single a P) := by
  have h : Reindex w (w ∘ Tuple.sort w) (Tuple.sort w).symm := ⟨by simp⟩
  have he := F.reindex a hF h hd hbar P
  rw [withinSign_stable _ (sort_stable w), one_smul] at he
  exact he

end Fields

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (hbar : Alg G.odd H)
    (hh : ∀ i, (derivatives G.odd H).D i hbar = 0)

def groupedInput (w : Fin l → Fin (n+1)) (P : Jets (Fin l) H) :
    Inputs G.odd (w ∘ Tuple.sort w) H :=
  inputWord G.odd (w ∘ Tuple.sort w) (a ∘ Tuple.sort w)
    (rename (Prod.map (Tuple.sort w).symm id) P)

include hh in
theorem bracket_regroup (hG : G.fields.Compatible) (w : Fin l → Fin (n+1))
    (hd : 0 < H+T) (P : Jets (Fin l) H) :
    G.bracket hbar hh (Tuple.monotone_sort w) hd (G.groupedInput a w P) =
      (totalsOp G.odd H).mkQ (remove G.odd H
        (wickBracket w (oddPlaces G.odd a) (G.fields.coeff a) (G.fields.letters a) hbar T P)) := by
  have he := G.fields.regroup a hG w hd hbar P
  rw [Fields.evaluate_word, Fields.evaluate_word] at he
  rw [groupedInput, bracket_word]
  exact congrArg ((totalsOp G.odd H).mkQ ∘ remove G.odd H) he

include hh in
/-- Symmetry as input operators, allowing independent changes of
both vertex numbering and the lettering used to present each word. -/
theorem bracket_permute (hG : G.fields.Compatible) (ρ : Equiv.Perm (Fin (n+1)))
    (hw : Parity (oddPlaces G.odd a) w (H+T)) (hd : 0 < H+T) (P : Jets (Fin l) H) :
    G.bracket hbar hh (Tuple.monotone_sort (ρ ∘ w)) hd (G.groupedInput a (ρ ∘ w) P) =
      G.bracket hbar hh (Tuple.monotone_sort w) hd (G.groupedInput a w P) := by
  rw [bracket_regroup _ _ _ _ hG, bracket_regroup _ _ _ _ hG]
  exact congrArg (project G.odd H)
    (wickBracket_permute ρ (G.fields.coeff a) (G.fields.letters a) hbar hw hh P)

end Operator.PairingData

end HTProof.Pairing
end

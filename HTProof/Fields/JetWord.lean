module

public import HTProof.Fields.IteratedBracket
public import Mathlib.Order.Sigma

/-!
# Concatenating a tuple of jet words

Layer F, statement F2. The words may have different lengths.
Index the letters lexicographically by vertex and position within
the word. The resulting owner function is monotone, and its fibres
recover the original labels and derivatives in their given order.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Graph Koszul
open scoped Classical

/-- A nonempty word of letters, each with a polynomial in the holomorphic derivatives. -/
structure JetWord (ι : Type) (H : ℕ) where
  len : ℕ
  pos : 0 < len
  label : Fin len → ι
  jet : Fin len → MvPolynomial (Fin H) ℂ

namespace JetWord

variable {ι : Type} {n H : ℕ} (x : Fin n → JetWord ι H)

abbrev Places := Σₗ i, Fin (x i).len

def size := Fintype.card (Places x)

def index : Fin (size x) ≃o Places x := Fintype.orderIsoFinOfCardEq _ rfl

def owner (j : Fin (size x)) := (ofLex (index x j)).1

def labels (j : Fin (size x)) : ι :=
  (x (owner x j)).label (ofLex (index x j)).2

def jets (j : Fin (size x)) :=
  (x (owner x j)).jet (ofLex (index x j)).2

def place (i : Fin n) (j : Fin (x i).len) : Fin (size x) :=
  (index x).symm (toLex ⟨i,j⟩)

theorem monotone_owner : Monotone (owner x) := by
  intro i j h
  rcases Sigma.Lex.le_def.mp ((index x).monotone h) with h' | ⟨h',_⟩
  · exact h'.le
  · exact h'.le

theorem owner_place (i : Fin n) (j : Fin (x i).len) : owner x (place x i j) = i := by
  simp [owner,place]

theorem labels_place (i : Fin n) (j : Fin (x i).len) :
    labels x (place x i j) = (x i).label j := by
  exact congrArg (fun p : Places x => (x (ofLex p).1).label (ofLex p).2)
    ((index x).apply_symm_apply (toLex ⟨i,j⟩))

theorem jets_place (i : Fin n) (j : Fin (x i).len) :
    jets x (place x i j) = (x i).jet j := by
  exact congrArg (fun p : Places x => (x (ofLex p).1).jet (ofLex p).2)
    ((index x).apply_symm_apply (toLex ⟨i,j⟩))

theorem place_strict (i : Fin n) : StrictMono (place x i) := by
  intro j k h
  apply (index x).symm.strictMono
  exact Sigma.Lex.right _ _ h

theorem place_surj {i : Fin n} {j : Fin (size x)} (h : owner x j = i) :
    ∃ k, place x i k = j := by
  subst i
  exact ⟨(ofLex (index x j)).2,(index x).symm_apply_apply _⟩

def degree (odd : ι → Bool) (u : JetWord ι H) := (oddPlaces odd u.label).card

theorem count_owner (odd : ι → Bool) :
    count (oddPlaces odd (labels x)) (owner x) = degree odd ∘ x := by
  funext i
  symm
  rw [Function.comp_apply,degree,count]
  refine Finset.card_bij (fun j _ => place x i j) ?_ ?_ ?_
  · intro j hj
    simpa [oddPlaces,owner_place,labels_place] using hj
  · exact fun _ _ _ _ h => (place_strict x i).injective h
  · intro j hj
    obtain ⟨k,rfl⟩ := place_surj x (Finset.mem_filter.mp hj).2
    exact ⟨k,by simpa [oddPlaces,owner_place,labels_place] using hj,rfl⟩

end JetWord
end HTProof.Pairing.Operator
end

module

public import HTProof.Fields.JetWord
public import HTProof.Fields.Regroup

/-!
# Recognizing a tuple of jet words by its fibres

Layers F and D, statements F1 and D1. Only the order of letters
within a vertex matters when reconstructing a tuple. The stable
sort by vertex therefore recovers exactly its concatenation, even
if the words have different lengths.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.JetWord

open scoped Classical

variable {ι : Type} {n H l : ℕ} (w : Fin l → Fin (n+1))
  (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ)

/-- The fibre, read in increasing order, is the specified word. -/
def Reads (i : Fin (n+1)) (y : JetWord ι H) : Prop :=
  ∃ f : Fin y.len → Fin l, StrictMono f ∧ (∀ j, w (f j) = i) ∧
    (∀ j, a (f j) = y.label j) ∧ (∀ j, u (f j) = y.jet j) ∧
    ∀ j, w j = i → ∃ k, f k = j

variable (x : Fin (n+1) → JetWord ι H)

theorem reads_owner (i : Fin (n+1)) : Reads (owner x) (labels x) (jets x) i (x i) :=
  ⟨place x i,place_strict x i,owner_place x i,labels_place x i,jets_place x i,
    fun _ h => place_surj x h⟩

theorem reads_sort {i : Fin (n+1)} {y : JetWord ι H} (hy : Reads w a u i y) :
    Reads (w ∘ Tuple.sort w) (a ∘ Tuple.sort w) (u ∘ Tuple.sort w) i y := by
  obtain ⟨f,hf,hw,ha,hu,hs⟩ := hy
  refine ⟨(Tuple.sort w).symm ∘ f,?_,?_,?_,?_,?_⟩
  · exact fun j k hjk => sort_stable w _ _ ((hw j).trans (hw k).symm) (hf hjk)
  · simp [hw]
  · simp [ha]
  · simp [hu]
  · intro j hj
    obtain ⟨k,hk⟩ := hs (Tuple.sort w j) hj
    exact ⟨k,by simp [hk]⟩

theorem reads_pack (hm : Monotone w) (hr : ∀ i, Reads w a u i (x i)) :
    ∃ e : Fin (size x) ≃o Fin l, w ∘ e = owner x ∧ a ∘ e = labels x ∧ u ∘ e = jets x := by
  choose f hf hw ha hu hs using hr
  let g : Places x → Fin l := fun p => f (ofLex p).1 (ofLex p).2
  have hg : StrictMono g := by
    rintro ⟨i,j⟩ ⟨k,m⟩ h
    change f i j < f k m
    rcases Sigma.Lex.lt_def.mp h with h' | ⟨h',hk⟩
    · apply lt_of_not_ge
      intro hie
      have he := hm hie
      rw [hw,hw] at he
      exact (not_lt_of_ge he) h'
    · change i = k at h'
      subst k
      exact hf i hk
  have hsur : Function.Surjective g := by
    intro j
    obtain ⟨k,hk⟩ := hs (w j) j rfl
    exact ⟨toLex ⟨w j,k⟩,hk⟩
  refine ⟨(index x).trans (hg.orderIsoOfSurjective g hsur),?_,?_,?_⟩
  · exact funext fun j => hw (owner x j) (ofLex (index x j)).2
  · exact funext fun j => ha (owner x j) (ofLex (index x j)).2
  · exact funext fun j => hu (owner x j) (ofLex (index x j)).2

theorem reads_unique (hm : Monotone w) (hr : ∀ i, Reads w a u i (x i))
    {M : Sort*} (F : ∀ {m}, (v : Fin m → Fin (n+1)) → (Fin m → ι) →
      (Fin m → MvPolynomial (Fin H) ℂ) → Monotone v → M) :
    F w a u hm = F (owner x) (labels x) (jets x) (monotone_owner x) := by
  obtain ⟨e,hw,ha,hu⟩ := reads_pack w a u x hm hr
  have hl : size x = l := by simpa using Fintype.card_congr e.toEquiv
  subst l
  have he := Subsingleton.elim e (OrderIso.refl _)
  rw [he] at hw ha hu
  change w = owner x at hw
  change a = labels x at ha
  change u = jets x at hu
  subst w a u
  rfl

end HTProof.Pairing.Operator.JetWord
end

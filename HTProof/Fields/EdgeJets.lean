module

public import HTProof.Fields.QuadraticJets

/-!
# Splitting an arbitrary input jet

Layer F, statement F1. The derivative variables of a paired letter
are those of its edge, with a minus sign at the target. The free
letters keep their own variables. Sorting these variables between
the two operations gives the word splitting used in U7.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial Graph
open scoped Classical

variable {n m k H T : ℕ} {ι : Type}

abbrev EdgeJets (m : ℕ) (ι : Type) (H : ℕ) := Jets (Fin m ⊕ ι) H

noncomputable def differences (m : ℕ) (ι : Type) (H : ℕ) :
    Jets (Letter m ι) H →ₐ[ℂ] EdgeJets m ι H :=
  aeval fun j => Sum.elim (fun e => X (.inl e,j.2))
    (Sum.elim (fun e => -X (.inl e,j.2)) (fun i => X (.inr i,j.2))) j.1

theorem differences_eq (x : ι × Fin H → ℂ) (P : Jets (Letter m ι) H) :
    aeval (fun j : (Fin m ⊕ ι) × Fin H =>
      Sum.elim (fun e => X (e,j.2)) (fun i => MvPolynomial.C (x (i,j.2))) j.1)
      (differences m ι H P) = substitute m x P := by
  let f : (Fin m ⊕ ι) × Fin H → Jets (Fin m) H := fun j =>
    Sum.elim (fun e => X (e,j.2)) (fun i => MvPolynomial.C (x (i,j.2))) j.1
  have he : (aeval f).comp (differences m ι H) = substitute m x := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e|e|i,a⟩ <;> simp [substitute, differences, f]
  exact DFunLike.congr_fun he P

noncomputable def wordJet (q : Fin k → Fin m × Fin H) (P : Jets ι H) : EdgeJets m ι H :=
  rename (fun i => (Sum.inr i.1,i.2)) P * ∏ j, X (.inl (q j).1,(q j).2)

theorem wordJet_induction {D : EdgeJets m ι H → Prop}
    (word : ∀ {b} (q : Fin b → Fin m × Fin H) (P : Jets ι H), D (wordJet q P))
    (add : ∀ R S, D R → D S → D (R + S)) (R : EdgeJets m ι H) : D R := by
  suffices ∀ {b} (q : Fin b → Fin m × Fin H) (P : Jets ι H), D (R * wordJet q P) by
    simpa [wordJet] using this (b := 0) Fin.elim0 1
  induction R using MvPolynomial.induction_on with
  | C c =>
    intro b q P
    have h := word q (MvPolynomial.C c * P)
    unfold wordJet at h ⊢
    rw [map_mul, rename_C, mul_assoc] at h
    exact h
  | add R S ih ih' =>
    intro b q P
    rw [add_mul]
    exact add _ _ (ih q P) (ih' q P)
  | mul_X R j ih =>
    intro b q P
    rcases j with ⟨e|i,a⟩
    · have he : R * X (Sum.inl e,a) * wordJet q P =
          R * wordJet (k := b+1) (Fin.cons (e,a) q) P := by
        unfold wordJet
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      rw [he]
      exact ih _ _
    · have h := ih q (X (i,a) * P)
      unfold wordJet at h ⊢
      rw [map_mul, rename_X, mul_assoc (X _)] at h
      rw [mul_assoc R]
      exact h

variable (G : Graph (n+1) (m+1)) (C : Finset (Fin (n+1)))

abbrev Stages (ι : Type) := Letter (G.edgeSet C).card (Letter (G.edgeSet C)ᶜ.card ι)

def toFree {a b : ℕ} (i : ι) : Letter a (Letter b ι) := .inr (.inr (.inr (.inr i)))

noncomputable def toEdge (j : Fin (m+1) × Fin H) : Stages G C ι × Fin H :=
  Sum.elim (fun p => (Sum.inl p.1,p.2))
    (fun p => (Sum.inr (Sum.inr (Sum.inl p.1)),p.2)) (G.splitLetter C j)

noncomputable def splitJets (ι : Type) (H : ℕ) :
    EdgeJets (m+1) ι H →ₐ[ℂ] Jets (Stages G C ι) H :=
  rename fun i => Sum.elim (fun e => toEdge G C (e,i.2)) (fun j => (toFree j,i.2)) i.1

theorem toEdge_inner (i : Fin (G.edgeSet C).card) (a : Fin H) :
    toEdge (ι := ι) G C (G.innerEdge C i,a) = (.inl i,a) := by
  simp [toEdge, splitLetter, (G.innerEdge C i).prop]

theorem toEdge_outer (i : Fin (G.edgeSet C)ᶜ.card) (a : Fin H) :
    toEdge (ι := ι) G C (G.outerEdge C i,a) = (.inr (.inr (.inl i)),a) := by
  simp [toEdge, splitLetter, Finset.mem_compl.mp (G.outerEdge C i).prop]

theorem splitJets_wordJet (q : Fin k → Fin (m+1) × Fin H) (P : Jets ι H) :
    splitJets G C ι H (wordJet q P) =
      withEdges (G.innerWord C q) (withEdges (G.outerWord C q) P) := by
  have hp {A B : Type} [CommMonoid B] (v : List A) (x : A → B) :
      (v.map x).prod = ∏ j, x (v.get j) := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  have he := G.splitWord_prod C q (fun j => (X (toEdge G C j) : Jets (Stages G C ι) H))
  simp only [hp, toEdge_inner, toEdge_outer] at he
  simp only [wordJet, splitJets, map_mul, map_prod, rename_X, Sum.elim_inl, withEdges,
    rename_rename, Function.comp_def, Sum.elim_inr, toFree]
  rw [← he]
  ring

end HTProof.Pairing

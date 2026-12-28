module

public import HTProof.Fields.GradedWick

/-!
# The bracket on graded symmetric inputs of fixed lengths

Layer F, statement F2. Fix a homogeneous basis and the number of
letters at each input. Use one jet polynomial for each string of basis
labels, allowing repetitions. Divide by graded symmetry separately
at each input and by the sum of the images of the input derivatives.
The output is realized in any algebra with even derivatives in which
the chosen jets obey the graded commutation rule.
-/

@[expose] public section

namespace HTProof.Pairing

open MvPolynomial
open scoped Classical

variable {l n H T : ℕ} {ι A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}
  {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

/-- Ordered words in basis elements, with a polynomial of derivatives on each. -/
abbrev Words (ι : Type) (l H : ℕ) := (Fin l → ι) →₀ Jets (Fin l) H

noncomputable def oddPlaces (odd : ι → Bool) (a : Fin l → ι) :=
  Finset.univ.filter fun i => odd (a i) = true

theorem oddPlaces_move (odd : ι → Bool) (a : Fin l → ι) (π : Equiv.Perm (Fin l)) :
    oddPlaces odd (a ∘ π.symm) = (oddPlaces odd a).map π.toEmbedding := by
  ext i
  simp [oddPlaces]

/-- The relations do not involve the pairing or the algebra of realizations. -/
noncomputable def inputRelations (odd : ι → Bool) (w : Fin l → Fin (n+1)) (H : ℕ) :
    Submodule ℂ (Words ι l H) :=
  Submodule.span ℂ {x | ∃ (a : Fin l → ι) (P : Jets (Fin l) H),
    (P ∈ inputDerivatives w H ∧ x = Finsupp.single a P) ∨
    ∃ π : Equiv.Perm (Fin l), (∀ i, w (π i) = w i) ∧
      x = Finsupp.single (a ∘ π.symm) (rename (Prod.map π id) P) -
        letterSign (oddPlaces odd a) π • Finsupp.single a P}

abbrev Inputs (odd : ι → Bool) (w : Fin l → Fin (n+1)) (H : ℕ) :=
  Words ι l H ⧸ inputRelations odd w H

noncomputable def inputWord (odd : ι → Bool) (w : Fin l → Fin (n+1))
    (a : Fin l → ι) (P : Jets (Fin l) H) : Inputs odd w H :=
  (inputRelations odd w H).mkQ (Finsupp.single a P)

theorem inputWord_move (odd : ι → Bool) (a : Fin l → ι) (P : Jets (Fin l) H)
    (h : ∀ i, w (π i) = w i) :
    inputWord odd w (a ∘ π.symm) (rename (Prod.map π id) P) =
      letterSign (oddPlaces odd a) π • inputWord odd w a P := by
  rw [inputWord, inputWord, ← map_smul, ← sub_eq_zero, ← map_sub,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨a,P,.inr ⟨π,h,rfl⟩⟩

theorem inputWord_total (odd : ι → Bool) (a : Fin l → ι) {P : Jets (Fin l) H}
    (h : P ∈ inputDerivatives w H) : inputWord odd w a P = 0 := by
  rw [inputWord, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨a,P,.inl ⟨h,rfl⟩⟩

/-- Homogeneous generators, their holomorphic jets, and scalar pairings. -/
structure Fields (d : Derivatives H A) (T : ℕ) (ι : Type) where
  odd : ι → Bool
  jet : ι → (Fin H → ℕ) → A
  step : ∀ i p a, d.D a (jet i p) = jet i (p + Pi.single a 1)
  commute : ∀ i j p q, jet i p * jet j q =
    (if odd i = true ∧ odd j = true then (-1 : ℂ) else 1) • (jet j q * jet i p)
  pair : ι → ι → ℂ
  parity : ∀ i j, pair i j ≠ 0 →
    (-1 : ℂ) ^ ((odd i).toNat + (odd j).toNat) = (-1 : ℂ) ^ (H+T-1)

namespace Fields

variable (F : Fields d T ι) (a : Fin l → ι)

def letters : Letters d l where
  jet i := F.jet (a i)
  step i := F.step (a i)

theorem super_letters : Super (oddPlaces F.odd a) (F.letters a) := by
  intro i j p q
  simpa [letters,oddPlaces] using F.commute (a i) (a j) p q

/-- A place is never paired with itself. Distinct places may have equal labels. -/
noncomputable def coeff (e : Edge l) : ℂ :=
  if (ofLex e).1 = (ofLex e).2 then 0 else F.pair (a (ofLex e).1) (a (ofLex e).2)

theorem pair_parity : PairParity (oddPlaces F.odd a) (F.coeff a) (H+T) := by
  intro e he
  unfold coeff at he
  split at he
  · contradiction
  rename_i h
  have hc : (oddPlaces F.odd a ∩ ends e).card =
      (F.odd (a (ofLex e).1)).toNat + (F.odd (a (ofLex e).2)).toNat := by
    rw [Finset.inter_comm, ends, Finset.inter_insert, Finset.singleton_inter]
    cases hi : F.odd (a (ofLex e).1) <;> cases hj : F.odd (a (ofLex e).2) <;>
      simp [oddPlaces,hi,hj,h]
  rw [hc]
  exact F.parity _ _ he

theorem coeff_move (π : Equiv.Perm (Fin l)) (e : Edge l) :
    F.coeff (a ∘ π.symm) (onEdges π e) = F.coeff a e := by
  simp [coeff, onEdges]

variable (w) (hbar : A)

noncomputable def evaluate : Words ι l H →ₗ[ℂ] A :=
  Finsupp.lsum ℂ fun a =>
    wickBracket w (oddPlaces F.odd a) (F.coeff a) (F.letters a) hbar T

theorem evaluate_word (P : Jets (Fin l) H) :
    F.evaluate w hbar (Finsupp.single a P) =
      wickBracket w (oddPlaces F.odd a) (F.coeff a) (F.letters a) hbar T P := by
  rw [evaluate, Finsupp.lsum_single]

variable {w}

theorem evaluate_move (hw : Monotone w) (hd : 0 < H+T) (h : ∀ i, w (π i) = w i)
    (P : Jets (Fin l) H) :
    F.evaluate w hbar (Finsupp.single (a ∘ π.symm) (rename (Prod.map π id) P)) =
      letterSign (oddPlaces F.odd a) π • F.evaluate w hbar (Finsupp.single a P) := by
  rw [evaluate_word, evaluate_word, oddPlaces_move]
  exact wickBracket_move (within_of_monotone hw h) hd (F.pair_parity a) (F.coeff_move a π)
    (F.super_letters a) (by simp [letters]) hbar P

theorem evaluate_relations (hw : Monotone w) (hd : 0 < H+T) (hh : ∀ i, d.D i hbar = 0) :
    inputRelations F.odd w H ≤ (outputDerivatives d).comap (F.evaluate w hbar) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,P,⟨hp,rfl⟩|⟨π,hπ,rfl⟩⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, evaluate_word]
    have he := congrArg
      (wickOnQuotient w (oddPlaces F.odd a) (F.coeff a) (F.letters a) hbar T hh)
      ((Submodule.Quotient.mk_eq_zero _).mpr hp)
    rw [map_zero, wickOnQuotient, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at he
    exact he
  · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul,
      evaluate_move _ _ _ hw hd hπ, sub_self]
    exact Submodule.zero_mem _

/-- The bracket on graded symmetric input words modulo total derivatives. -/
noncomputable def bracket (hw : Monotone w) (hd : 0 < H+T) (hh : ∀ i, d.D i hbar = 0) :
    Inputs F.odd w H →ₗ[ℂ] A ⧸ outputDerivatives d :=
  (inputRelations F.odd w H).mapQ _ (F.evaluate w hbar) (F.evaluate_relations hbar hw hd hh)

theorem bracket_word (hw : Monotone w) (hd : 0 < H+T) (hh : ∀ i, d.D i hbar = 0)
    (P : Jets (Fin l) H) :
    F.bracket hbar hw hd hh (inputWord F.odd w a P) =
      (outputDerivatives d).mkQ
        (wickBracket w (oddPlaces F.odd a) (F.coeff a) (F.letters a) hbar T P) := by
  rw [bracket, inputWord, Submodule.mkQ_apply, Submodule.mapQ_apply, evaluate_word]
  rfl

end Fields

end HTProof.Pairing

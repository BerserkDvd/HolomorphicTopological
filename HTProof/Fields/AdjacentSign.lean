module

public import HTProof.Fields.WordPermutation

/-!
# The sign of an adjacent transposition

Layer F, statement F2. The two letters being exchanged are the only
possible inversion. This also works when the tuple has a prefix.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator

open Koszul
open scoped Classical

variable {k l n H : ℕ} {ι A : Type}

theorem adjacentSign (odd : ι → Bool) (a : Fin l → ι) (i j : Fin l) (h : i.val+1 = j.val) :
    letterSign (oddPlaces odd a) (Equiv.swap i j) = exchange odd (a i) (a j) := by
  have he (x y : Fin l) : (x < y ∧ Equiv.swap i j y < Equiv.swap i j x) ↔
      (x = i ∧ y = j) := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [letterSign_eq]
  simp only [he]
  have hp (x : Fin l) :
      (∏ y ∈ oddPlaces odd a, if x = i ∧ y = j then (-1 : ℂ) else 1) =
        if x = i then (if j ∈ oddPlaces odd a then (-1 : ℂ) else 1) else 1 := by
    by_cases hi : x = i <;> simp [hi]
  simp only [hp]
  simp [exchange,oddPlaces,ite_and]

theorem append_swap (v : Fin k → A) (u : Fin l → A) (i j : Fin l) :
    Fin.append v (u ∘ Equiv.swap i j) =
      Fin.append v u ∘ Equiv.swap (Fin.natAdd k i) (Fin.natAdd k j) := by
  funext p
  induction p using Fin.addCases with
  | left p =>
    have h (q : Fin l) : Fin.castAdd l p ≠ Fin.natAdd k q := by
      simp [Fin.ext_iff]
      omega
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (h i) (h j)]
    simp
  | right p =>
    simp only [Fin.append_right,Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]

theorem input_adjacent (odd : ι → Bool) (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (u : Fin l → MvPolynomial (Fin H) ℂ) (i j : Fin l)
    (h : i.val+1 = j.val) (hw : w i = w j) :
    inputWord odd w (a ∘ Equiv.swap i j) (tensorJets (u ∘ Equiv.swap i j)) =
      exchange odd (a i) (a j) • inputWord odd w a (tensorJets u) := by
  have hv (p) : w (Equiv.swap i j p) = w p := by
    by_cases hi : p = i
    · simp [hi,hw]
    by_cases hj : p = j
    · simp [hj,hw]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hm := inputWord_move odd a (tensorJets u) hv
  rw [Equiv.symm_swap,adjacentSign odd a i j h] at hm
  rw [← rename_tensorJets,Equiv.symm_swap]
  exact hm

end HTProof.Pairing.Operator
end

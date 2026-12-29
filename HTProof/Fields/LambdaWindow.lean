module

public import HTProof.Fields.AdjacentSign
public import HTProof.Fields.AppendJets
public import HTProof.Fields.SpectatorJets

/-!
# One word between fixed letters

Layer F, for statement F2 of `SPEC.md`, section 4, for inputs with momenta. To see how a bracket
depends on the word at one vertex `v`, the letters of all vertices are written in a list: the
letters of the vertices before `v`, the word at `v`, and the letters of the vertices after `v`
(`join`). The word in the middle can vary, also in its length.

* `fill X Z` inserts a polynomial in the derivatives of the middle word between fixed polynomials
  `X` and `Z` of the other letters. By `fill_total` a total derivative of the middle word is the sum
  of the derivatives of all letters at `v`.
* `owners` assigns the vertices to the letters of the list.
* `adjacent`: the exchange of two neighbouring letters at the same vertex preserves the vertices of
  all letters and the order of the letters at different vertices (`Within`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι κ σ : Type} {H T n m k l : ℕ}

open Operator Operator.JetWord

/-- The list which consists of the lists `x`, `y` and `z`. -/
def join (x : Fin k → ι) (y : Fin l → ι) (z : Fin m → ι) :=
  Fin.append x (Fin.append y z)

/-- The position in the whole list of the letter `i` of the middle list. -/
def pos (k m : ℕ) (i : Fin l) := Fin.natAdd k (Fin.castAdd m i)

/-- The entry of the whole list at the position `pos k m i` is the entry `i` of the middle list. -/
theorem join_pos (x : Fin k → ι) (y : Fin l → ι) (z : Fin m → ι) (i : Fin l) :
    join x y z (pos k m i) = y i := by simp [join,pos]

/-- An exchange of two entries of the first of two lists is an exchange of two entries of the whole
list. -/
theorem first_swap (y : Fin l → ι) (z : Fin m → ι) (i j : Fin l) :
    Fin.append (y ∘ Equiv.swap i j) z =
      Fin.append y z ∘ Equiv.swap (Fin.castAdd m i) (Fin.castAdd m j) := by
  funext p
  induction p using Fin.addCases with
  | left p =>
    simp only [Fin.append_left,Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
  | right p =>
    have h (q : Fin l) : Fin.natAdd l p ≠ Fin.castAdd m q := by
      simp [Fin.ext_iff]
      omega
    simp [Equiv.swap_apply_of_ne_of_ne (h i) (h j)]

/-- An exchange of two entries of the middle list is an exchange of two entries of the whole list.
-/
theorem join_swap (x : Fin k → ι) (y : Fin l → ι) (z : Fin m → ι) (i j : Fin l) :
    join x (y ∘ Equiv.swap i j) z =
      join x y z ∘ Equiv.swap (pos k m i) (pos k m j) := by
  rw [join,first_swap,append_swap]
  rfl

/-- The polynomials in the derivatives of one letter. -/
abbrev Single (H : ℕ) := MvPolynomial (Fin H) ℂ

/-- **The insertion of a polynomial of the middle letters** between the polynomials `X` and `Z` of
the letters before and after them, as a linear map. -/
def fill (X : Jets (Fin k) H) (Z : Jets (Fin m) H) (l : ℕ) :
    Jets (Fin l) H →ₗ[ℂ] Jets (Fin (k+(l+m))) H :=
  (appendPolynomial X (l+m)).comp
    ((LinearMap.mulRight ℂ (rename (Prod.map (Fin.natAdd l) id) Z)).comp
      (rename (Prod.map (Fin.castAdd m) id)).toLinearMap)

/-- For products of polynomials of the single letters the insertion is the product for the whole
list. -/
theorem fill_tensor (x : Fin k → Single H) (y : Fin l → Single H) (z : Fin m → Single H) :
    fill (tensorJets x) (tensorJets z) l (tensorJets y) = tensorJets (join x y z) := by
  rw [join,← append_tensor,← append_tensor]
  rfl

/-- The vertices of the letters of the whole list: the letters of the middle list are at the vertex
`v`, and the others are at the vertices given by `u` and `w`. -/
def owners (u : Fin k → Fin (n+1)) (v : Fin (n+1)) (w : Fin m → Fin (n+1)) (l : ℕ) :=
  join u (fun _ : Fin l => v) w

/-- **A total derivative of the middle word**, plus a component of a momentum, becomes the
derivative of the letters at the vertex `v` plus this component, if no other letters are at `v`. -/
theorem fill_total (X : Jets (Fin k) H) (Z : Jets (Fin m) H)
    {u : Fin k → Fin (n+1)} {v : Fin (n+1)} {w : Fin m → Fin (n+1)}
    (hu : ∀ i, u i ≠ v) (hw : ∀ i, w i ≠ v) (ν : Mom H) (a : Fin H)
    (P : Jets (Fin l) H) :
    fill X Z l (shifted ν a * P) =
      (atInput (owners u v w l) v a + MvPolynomial.C (ν a)) * fill X Z l P := by
  have ht : rename (Prod.map (Fin.natAdd k) id)
      (rename (Prod.map (Fin.castAdd m) id) (total a : Jets (Fin l) H)) =
      atInput (owners u v w l) v a := by
    simp [atInput,owners,join,Fin.sum_univ_add,total,hu,hw]
  simp only [fill,appendPolynomial,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,AlgHom.toLinearMap_apply,shifted,map_mul,map_add,rename_C,ht]
  ring

/-- The exchange of two neighbouring letters at the same vertex preserves the vertices of all
letters and the order of the letters at different vertices. -/
theorem adjacent {w : Fin l → Fin (n+1)} (i j : Fin l)
    (h : i.val+1 = j.val) (hw : w i = w j) : Within w (Equiv.swap i j) where
  owner p := by
    by_cases hi : p = i
    · simp [hi,hw]
    by_cases hj : p = j
    · simp [hj,hw]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  across p q hpq := by
    have h₁ : ¬(p = i ∧ q = j) := fun ⟨hi,hj⟩ => hpq (by rwa [hi,hj])
    have h₂ : ¬(p = j ∧ q = i) := fun ⟨hi,hj⟩ => hpq (by rw [hi,hj,hw])
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

end HTProof.Pairing.Lambda
end

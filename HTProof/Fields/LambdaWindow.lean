module

public import HTProof.Fields.AdjacentSign
public import HTProof.Fields.AppendJets
public import HTProof.Fields.SpectatorJets

/-!
# A varying input between fixed words

F2. Insert a word between two lists of fixed letters. Its ownership
and position are arbitrary. Its derivative has no other contributions
provided the fixed letters all belong to other vertices.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Lambda

open MvPolynomial Graph
open scoped Classical

variable {ι κ σ : Type} {H T n m k l : ℕ}

open Operator Operator.JetWord

def join (x : Fin k → ι) (y : Fin l → ι) (z : Fin m → ι) :=
  Fin.append x (Fin.append y z)

def pos (k m : ℕ) (i : Fin l) := Fin.natAdd k (Fin.castAdd m i)

theorem join_pos (x : Fin k → ι) (y : Fin l → ι) (z : Fin m → ι) (i : Fin l) :
    join x y z (pos k m i) = y i := by simp [join,pos]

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

theorem join_swap (x : Fin k → ι) (y : Fin l → ι) (z : Fin m → ι) (i j : Fin l) :
    join x (y ∘ Equiv.swap i j) z =
      join x y z ∘ Equiv.swap (pos k m i) (pos k m j) := by
  rw [join,first_swap,append_swap]
  rfl

abbrev Single (H : ℕ) := MvPolynomial (Fin H) ℂ

def fill (X : Jets (Fin k) H) (Z : Jets (Fin m) H) (l : ℕ) :
    Jets (Fin l) H →ₗ[ℂ] Jets (Fin (k+(l+m))) H :=
  (appendPolynomial X (l+m)).comp
    ((LinearMap.mulRight ℂ (rename (Prod.map (Fin.natAdd l) id) Z)).comp
      (rename (Prod.map (Fin.castAdd m) id)).toLinearMap)

theorem fill_tensor (x : Fin k → Single H) (y : Fin l → Single H) (z : Fin m → Single H) :
    fill (tensorJets x) (tensorJets z) l (tensorJets y) = tensorJets (join x y z) := by
  rw [join,← append_tensor,← append_tensor]
  rfl

def owners (u : Fin k → Fin (n+1)) (v : Fin (n+1)) (w : Fin m → Fin (n+1)) (l : ℕ) :=
  join u (fun _ : Fin l => v) w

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

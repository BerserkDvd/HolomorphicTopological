module

public import HTProof.Fields.ProbeField

/-!
# Extracting a multilinear coefficient

Layer F, F3. Select a parameter coefficient that forces every
component to occur exactly once. Its normalization on the identity
tuple is independent of the conserved momentum.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Probe

open Koszul Operator Graph MvPolynomial
open scoped Classical

variable {ι : Type} {k n H T : ℕ}

variable (odd : ι → Bool) (a : Fin (k+1) → ι)

private theorem pairs_ne (b : Fin n → Fin n → ℂ) (h : ∀ i j, b i j ≠ 0)
    (l : List (Fin n)) : koszulPairs b l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons i l ih =>
    rw [koszulPairs]
    refine mul_ne_zero ?_ ih
    clear ih
    induction l with
    | nil => exact one_ne_zero
    | cons j l h' => exact mul_ne_zero (h i j) h'

private theorem coefficient_factor (H T : ℕ) (b : Fin n → ι) (j : Fin n → Fin (k+1)) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ p : Fin (k+1) × Fin H → ℂ,
      (field odd a T p).coefficient b j = z • tagProduct (tags odd a H T) j := by
  refine ⟨koszulPairs (fun i l => interchange (tags odd a H T (j i)).card
    (forms H T (j l)).card) (indices Finset.univ),?_,fun _ => rfl⟩
  exact pairs_ne _ (fun _ _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) _

structure Detector (H T : ℕ) where
  K : Finset (Tags (k+1))
  c : ℂ
  ne : c ≠ 0
  diag : ∀ p : Fin (k+1) × Fin H → ℂ,
    Grassmann.coeff K ((field odd a T p).coefficient a id) = c
  vanish : ∀ {n : ℕ} (p : Fin (k+1) × Fin H → ℂ) (b : Fin n → ι)
    (j : Fin n → Fin (k+1)), ¬ Function.Bijective j →
    Grassmann.coeff K ((field odd a T p).coefficient b j) = 0

def detector (H T : ℕ) : Detector odd a H T := Classical.choice (by
  obtain ⟨K,hK,hv⟩ := select_tags _ (tags_disjoint (H := H) (T := T) odd a)
    (fun i => toLex (i,0)) (tags_mem odd a)
  obtain ⟨z,hz,h⟩ := coefficient_factor odd a H T a id
  refine ⟨⟨K,_,mul_ne_zero hz hK,?_,?_⟩⟩
  · intro p
    rw [h,map_smul,smul_eq_mul]
  · intro n p b j hj
    obtain ⟨w,_,hw⟩ := coefficient_factor odd a H T b j
    rw [hw,map_smul,show Grassmann.coeff K (tagProduct (tags odd a H T) j) = 0 from
      Classical.byContradiction fun hn => hj (hv j hn),smul_zero])

variable {odd a} (D : Detector odd a H T)

theorem Detector.wrong_length (p : Fin (k+1) × Fin H → ℂ) (b : Fin n → ι)
    (hn : n ≠ k+1) (P : Jets (Fin n) H) :
    Grassmann.coeff D.K ((field odd a T p).integrateJets b P) = 0 := by
  rw [TestField.integrateJets_apply,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul,D.vanish p b j,smul_zero]
  intro hj
  exact hn (by simpa using Fintype.card_congr (Equiv.ofBijective j hj))

end HTProof.Pairing.Probe
end

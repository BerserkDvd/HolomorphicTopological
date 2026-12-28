module

public import HTProof.Fields.KoszulBlocks

/-!
# Koszul signs of two successive Wick contractions

Layer F, statement F1. The inner contraction orders its pairs first
and leaves its free letters in input order. In the second contraction
the unpaired letters are written in the fixed output order. Compare
this calculation with moving all pairs to the front at once.
-/

@[expose] public section

namespace HTProof.Pairing.Koszul

open Graph
open scoped Classical

variable {l n m : ℕ}

/-- Place the selected pairs first in edge order b. Leave the other
letters in input order a. -/
def pack (J : Fin l → Prop) (a b : Order l) : Order l :=
  fun i j => (J i ∧ ¬J j) ∨ (J i ∧ J j ∧ b i j) ∨ (¬J i ∧ ¬J j ∧ a i j)

private theorem local_flip (I J : Fin l → Prop) [DecidablePred I] [DecidablePred J] (a b : Order l) (i j : Fin l)
    (hi : J i → I i) (hj : J j → I j) :
    flip (front (fun x => ¬I x) a i j) (front J b i j) =
      (if I i ∧ I j then flip (a i j) (pack J a b i j) else 1) *
      (if ¬J i ∧ ¬J j then flip (front (fun x => ¬I x) a i j) (b i j) else 1) *
      ((if J i ∧ ¬I j then (-1 : ℂ) else 1) * (if J j ∧ ¬I i then (-1 : ℂ) else 1)) := by
  by_cases h₁ : I i <;> by_cases h₂ : I j <;> by_cases h₃ : J i <;> by_cases h₄ : J j <;>
    simp_all [pack, front, flip]

private theorem signs_filter (s : Finset (Fin l)) (P : Fin l → Prop) [DecidablePred P] (a b : Order l) :
    signs (s.filter P) a b =
      ∏ i ∈ s, ∏ j ∈ s, if i < j then
        (if P i ∧ P j then flip (a i j) (b i j) else 1) else 1 := by
  simp only [signs, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : P i
  · rw [ite_eq_left hi]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : P j <;> simp [hi,hj]
  · simp [hi]

/-- Split the reordering into the two genuine Wick reorderings and
the interchange of inner pairs with spectator vertices. -/
theorem split (s : Finset (Fin l)) (I J : Fin l → Prop) [DecidablePred I] [DecidablePred J] (h : ∀ i, J i → I i)
    (a b : Order l) :
    signs s (front (fun i => ¬I i) a) (front J b) =
      signs (s.filter I) a (pack J a b) *
        signs (s.filter fun i => ¬J i) (front (fun i => ¬I i) a) b *
          ∏ i ∈ s, ∏ j ∈ s, if J i ∧ ¬I j then (-1 : ℂ) else 1 := by
  rw [signs_filter s I, signs_filter s (fun i => ¬J i),
    ← triangles s (fun i j => if J i ∧ ¬I j then (-1 : ℂ) else 1)
      (by intro i; by_cases hi : J i <;> simp [hi, h i])]
  unfold signs
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact local_flip I J a b i j (h i) (h j)
  · simp [hij]

variable (s : Finset (Fin l)) (w : Fin l → Fin n) (e : Fin l → Fin (m+1))
  (C : Finset (Fin n)) (E : Finset (Fin m))

/-- The sign calculated by the inner pairing followed by the outer
pairing. The last rank in e groups the final free letters. -/
noncomputable def nestedSigns : ℂ :=
  signs (s.filter fun i => w i ∈ C) (grouped w)
      (pack (fun i => e i ∈ marked E) (grouped w) (grouped e)) *
    signs (s.filter fun i => e i ∉ marked E)
      (front (fun i => w i ∉ C) (grouped w)) (grouped e)

theorem wick {d : ℕ} (hw : Parity s w d) (he : EdgeParity s e d)
    (h : ∀ i, e i ∈ marked E → w i ∈ C) :
    nestedSigns s w e C E =
      shuffleSign d Cᶜ C * signs s (grouped w) (grouped e) *
        shuffleSign (d-1) E Eᶜ := by
  have ht := split s (fun i => w i ∈ C) (fun i => e i ∈ marked E) h (grouped w) (grouped e)
  have hs := spectators hw he Cᶜ E
  simp only [Finset.mem_compl] at hs
  rw [hs, mul_one] at ht
  have hv := vertex_sign hw Cᶜ
  simp only [Finset.mem_compl, compl_compl] at hv
  rw [nestedSigns, ← ht, ← hv, ← edge_sign he E, signs_symm s (grouped w) (front _ _),
    signs_trans, signs_trans]

end HTProof.Pairing.Koszul

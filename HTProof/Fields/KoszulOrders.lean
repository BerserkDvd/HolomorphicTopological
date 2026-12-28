module

public import HTProof.Fields.InsertionSigns

/-!
# Koszul signs for a change of order

Layer F, statement F1. Compare two orders on the same labelled symbols.
Each unordered pair of odd symbols contributes a minus sign precisely
when its relative order changes. In a stable partition one may count
the symbols in each fibre instead.
-/

@[expose] public section

namespace HTProof.Pairing

open Graph
open scoped Classical

namespace Koszul

variable {l n : ℕ}

abbrev Order (l : ℕ) := Fin l → Fin l → Prop

noncomputable def flip (a b : Prop) : ℂ := if a ↔ b then 1 else -1

noncomputable def signs (s : Finset (Fin l)) (a b : Order l) : ℂ :=
  ∏ i ∈ s, ∏ j ∈ s, if i < j then flip (a i j) (b i j) else 1

theorem signs_trans (s : Finset (Fin l)) (a b c : Order l) :
    signs s a b * signs s b c = signs s a c := by
  unfold signs
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · by_cases ha : a i j <;> by_cases hb : b i j <;> by_cases hc : c i j <;>
      simp [h,flip,ha,hb,hc]
  · simp [h]

theorem signs_symm (s : Finset (Fin l)) (a b : Order l) :
    signs s a b = signs s b a := by
  simp only [signs, flip, iff_comm (a := _) (b := _)]

def grouped (w : Fin l → Fin n) : Order l :=
  fun i j => w i < w j ∨ (w i = w j ∧ i < j)

def front (P : Fin l → Prop) (a : Order l) : Order l :=
  fun i j => (P i ∧ ¬P j) ∨ ((P i ↔ P j) ∧ a i j)

noncomputable def count (s : Finset (Fin l)) (w : Fin l → Fin n) (v : Fin n) :=
  (s.filter fun i => w i = v).card

theorem triangles (s : Finset (Fin l)) (f : Fin l → Fin l → ℂ)
    (h : ∀ i, f i i = 1) :
    (∏ i ∈ s, ∏ j ∈ s, if i < j then f i j * f j i else 1) =
      ∏ i ∈ s, ∏ j ∈ s, f i j := by
  have hh (i j : Fin l) : (if i < j then f i j * f j i else 1) =
      (if i < j then f i j else 1) * (if i < j then f j i else 1) := by split <;> simp
  simp only [hh, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => if i < j then f j i else 1), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [hij, hij.not_gt]
  · simp [hij, h]
  · simp [hij, hij.not_gt]

theorem fibres (s : Finset (Fin l)) (w : Fin l → Fin n) (f : Fin n → Fin n → ℂ) :
    (∏ i ∈ s, ∏ j ∈ s, f (w i) (w j)) =
      ∏ a, ∏ b, f a b ^ (count s w a * count s w b) := by
  rw [← Finset.prod_fiberwise s w]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h (i) (hi : i ∈ s.filter fun i => w i = a) :
      (∏ j ∈ s, f (w i) (w j)) = ∏ b, f a b ^ count s w b := by
    rw [(Finset.mem_filter.mp hi).2, ← Finset.prod_fiberwise s w]
    refine Finset.prod_congr rfl fun b _ => ?_
    unfold count
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.prod_congr rfl h, Finset.prod_const, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← pow_mul, mul_comm]
  rfl

noncomputable def crossFactor (S : Finset (Fin n)) (a b : Fin n) : ℂ :=
  if a ∈ S ∧ b ∉ S ∧ b < a then -1 else 1

theorem signs_front (s : Finset (Fin l)) (w : Fin l → Fin n) (S : Finset (Fin n)) :
    signs s (grouped w) (front (fun i => w i ∈ S) (grouped w)) =
      ∏ a, ∏ b, crossFactor S a b ^ (count s w a * count s w b) := by
  rw [← fibres, ← triangles _ (fun i j => crossFactor S (w i) (w j)) (by simp [crossFactor])]
  unfold signs
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rcases lt_trichotomy (w i) (w j) with he|he|he
    · by_cases hi : w i ∈ S <;> by_cases hj : w j ∈ S <;>
        simp [h, flip, grouped, front, crossFactor, he, he.not_gt, hi, hj]
    · simp [h, flip, grouped, front, crossFactor, he]
    · by_cases hi : w i ∈ S <;> by_cases hj : w j ∈ S <;>
        simp [h, flip, grouped, front, crossFactor, he, he.not_gt, he.ne', hi, hj]
  · simp [h]

end Koszul

end HTProof.Pairing

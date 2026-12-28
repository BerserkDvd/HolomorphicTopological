module

public import HTProof.Universal.GraphCollisionTrace
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Orientation of the ordered collision

Layer U, statement U8(d). Count the inversions of the actual vertex
permutation in the mixed integral. They come from relative vertices
passing exterior vertices and from the root passing exterior vertices.
-/

@[expose] public section

namespace HTProof.Graph

variable {n m s H T k : ℕ}

theorem crossings_sign (A B : Finset (Fin n)) :
    (-1 : ℤˣ) ^ crossings A B =
      ∏ j, ∏ i ∈ Finset.Iio j, if j ∈ A ∧ i ∈ B then (-1 : ℤˣ) else 1 := by
  have hp (j : Fin n) : (B.filter fun i => i < j) = Finset.Iio j ∩ B := by
    ext i
    simp [and_comm]
  have hg (j : Fin n) : (∏ i ∈ Finset.Iio j, if j ∈ A ∧ i ∈ B then (-1 : ℤˣ) else 1) =
      if j ∈ A then (-1 : ℤˣ) ^ (B.filter fun i => i < j).card else 1 := by
    by_cases h : j ∈ A
    · simp only [h, true_and, ↓reduceIte, hp, Finset.prod_ite_mem, Finset.prod_const]
    · simp [h]
  simp only [hg, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum, crossings]

variable (C : Finset (Fin (n + 1))) (hc : C.card = s + 1)

private def relativeVertices (C : Finset (Fin (n + 1))) :=
  C.filter fun i => ∃ j ∈ C, i < j

private theorem relative_iff {i : Fin (n + 1)} (hi : i ∈ C) :
    i ∈ relativeVertices C ↔ (C.orderIsoOfFin hc).symm ⟨i,hi⟩ < Fin.last s := by
  rw [relativeVertices, Finset.mem_filter, and_iff_right hi]
  constructor
  · rintro ⟨j,hj,h⟩
    have h' := (C.orderIsoOfFin hc).symm.strictMono
      (show (⟨i,hi⟩ : ↥C) < ⟨j,hj⟩ from h)
    exact h'.trans_le (Fin.le_last _)
  · intro h
    refine ⟨_,(C.orderIsoOfFin hc (Fin.last s)).prop,?_⟩
    have h' := (C.orderIsoOfFin hc).strictMono h
    rw [OrderIso.apply_symm_apply] at h'
    exact h'

private theorem inner_before_outer {i j : Fin (n + 1)} (hi : i ∈ C) (hj : j ∉ C) :
    vertexOrder C hc i < vertexOrder C hc j ↔ i ∈ relativeVertices C := by
  rw [relative_iff C hc hi]
  change orderVertex C hc i < orderVertex C hc j ↔ _
  rw [orderVertex, orderVertex, dite_eq_left hi, dite_eq_right hj]
  generalize (C.orderIsoOfFin hc).symm ⟨i,hi⟩ = v
  induction v using Fin.lastCases with
  | last => simp [Fin.le_last]
  | cast v =>
    simp only [Fin.lastCases_castSucc, Fin.castSucc_lt_last, iff_true, Fin.castSucc_lt_castSucc_iff]
    simp [partitionVertices, Fin.lt_def]
    omega

theorem vertexOrder_strictMonoOn : StrictMonoOn (vertexOrder C hc) (C : Set (Fin (n + 1))) := by
  intro i hi j hj hij
  change i ∈ C at hi
  change j ∈ C at hj
  have h := (C.orderIsoOfFin hc).symm.strictMono
    (show (⟨i,hi⟩ : ↥C) < ⟨j,hj⟩ from hij)
  change orderVertex C hc i < orderVertex C hc j
  rw [orderVertex, orderVertex, dite_eq_left hi, dite_eq_left hj]
  generalize (C.orderIsoOfFin hc).symm ⟨i,hi⟩ = u at *
  generalize (C.orderIsoOfFin hc).symm ⟨j,hj⟩ = v at *
  induction u using Fin.lastCases with
  | last => exact absurd h (Fin.le_last v).not_gt
  | cast u =>
    induction v using Fin.lastCases with
    | last => simp
    | cast v =>
      simp only [Fin.lastCases_castSucc, partitionVertices, Equiv.symm_trans_apply,
        Equiv.symm_symm, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castSucc,
        finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      exact h

theorem vertexOrder_strictMonoOn_compl :
    StrictMonoOn (vertexOrder C hc) (Cᶜ : Finset (Fin (n + 1))) := by
  intro i hi j hj hij
  have h := (outerVertex C).symm.strictMono (show (⟨i,hi⟩ : ↥(Cᶜ)) < ⟨j,hj⟩ from hij)
  change orderVertex C hc i < orderVertex C hc j
  rw [orderVertex, orderVertex, dite_eq_right (Finset.mem_compl.mp hi),
    dite_eq_right (Finset.mem_compl.mp hj)]
  simp only [partitionVertices, Equiv.symm_trans_apply, Equiv.symm_symm,
    finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castSucc, finCongr_symm, finCongr_apply,
    Fin.val_cast, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  exact h

theorem vertexOrder_sign : Equiv.Perm.sign (vertexOrder C hc) = (-1 : ℤˣ) ^ vertexCrossings C := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, vertexCrossings]
  rw [pow_add, crossings_sign, crossings_sign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i < j := Finset.mem_Iio.mp hi
  let R := relativeVertices C
  change (if vertexOrder C hc i < vertexOrder C hc j then 1 else -1) =
    (if j ∈ R ∧ i ∈ Cᶜ then -1 else 1) * (if j ∈ Cᶜ ∧ i ∈ C \ R then -1 else 1)
  by_cases h : i ∈ C <;> by_cases h' : j ∈ C
  · simp [h, h', vertexOrder_strictMonoOn C hc h h' hij]
  · have hh : vertexOrder C hc i < vertexOrder C hc j ↔ i ∈ R := inner_before_outer C hc h h'
    have hj : j ∉ R := fun hj => h' (Finset.mem_filter.mp hj).1
    by_cases hi : i ∈ R <;> simp [h, h', hj, hh, hi]
  · have hh : vertexOrder C hc i < vertexOrder C hc j ↔ j ∉ R := by
      rw [← (inner_before_outer C hc h' h), not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h ((vertexOrder C hc).injective.ne hij.ne)⟩
    by_cases hj : j ∈ R <;> simp [h, h', hh, hj]
  · have hj : j ∉ R := fun hj => h' (Finset.mem_filter.mp hj).1
    simp [h, h', hj, vertexOrder_strictMonoOn_compl C hc (Finset.mem_compl.mpr h)
      (Finset.mem_compl.mpr h') hij]

end HTProof.Graph

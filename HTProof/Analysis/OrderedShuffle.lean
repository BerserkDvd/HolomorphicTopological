module

public import HTProof.Analysis.GrassmannExt

/-!
# Stable partition of a product with a common interchange factor

Layer A. The two output lists retain their original order.
-/

@[expose] public section
namespace HTProof.Grassmann
variable {α R : Type*} [Ring R] [Algebra ℂ R] {s : ℂ} {w : α → R}

private theorem move_past (h : ∀ i j, w i * w j = s • (w j * w i)) (i : α) (l : List α) :
    w i * (l.map w).prod = s ^ l.length • ((l.map w).prod * w i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,h,smul_mul_assoc,mul_assoc,ih,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ',mul_assoc]

theorem ordered_shuffle (p : α → Prop) [DecidablePred p]
    (h : ∀ i j, w i * w j = s • (w j * w i)) (l : List α) :
    (l.map w).prod = s ^ invCount p l •
      (((l.filter fun i => p i).map w).prod * ((l.filter fun i => ¬p i).map w).prod) := by
  induction l with
  | nil => simp [invCount]
  | cons i l ih =>
    by_cases hi : p i
    · simp only [List.map_cons,List.prod_cons,invCount,hi,↓reduceIte,zero_add,
        List.filter_cons_of_pos,decide_true,not_true_eq_false,decide_false,
        Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg]
      rw [ih,mul_smul_comm,mul_assoc]
    · simp only [List.map_cons,List.prod_cons,invCount,hi,↓reduceIte,decide_false,
        Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg,decide_true,
        List.filter_cons_of_pos]
      rw [ih,mul_smul_comm,← mul_assoc,move_past h,smul_mul_assoc,smul_smul,← pow_add,
        mul_assoc,add_comm]

theorem sorted_filter {m : ℕ} (S : Finset (Fin m)) :
    ((List.finRange m).filter fun i => i ∈ S) =
      (List.finRange S.card).map (fun i => (S.orderIsoOfFin rfl i).val) := by
  refine ((List.sortedLT_finRange m).pairwise.filter _).sortedLT.eq_of_mem_iff
    ((List.sortedLT_finRange _).pairwise.map (fun i => (S.orderIsoOfFin rfl i).val) fun _ _ h =>
      (S.orderIsoOfFin rfl).strictMono h).sortedLT fun e => ?_
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
  constructor
  · intro h
    exact ⟨(S.orderIsoOfFin rfl).symm ⟨e,h⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (S.orderIsoOfFin rfl i).prop

end HTProof.Grassmann

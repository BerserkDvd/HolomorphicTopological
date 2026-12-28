module

public import HTProof.Analysis.GrassmannExt

/-!
# Counting signs of ordered exterior products

Layer A. An ordered shuffle counts exactly the unmarked predecessors of
each marked index. Expanding each entry into a block of the same length
multiplies this count by the square of the length.
-/

@[expose] public section

namespace HTProof.Grassmann

variable {α β : Type*} (p : α → Prop) [DecidablePred p]

theorem invCount_snoc (l : List α) (a : α) :
    invCount p (l ++ [a]) = invCount p l +
      if p a then (l.filter fun i => ¬p i).length else 0 := by
  induction l with
  | nil => simp [invCount]
  | cons i l ih =>
    by_cases hi : p i <;> by_cases ha : p a <;>
      simp [invCount, ih, hi, ha]
    omega

theorem invCount_blocks (l : List α) (v : List β) :
    invCount (fun i : α × β => p i.1) (l.flatMap fun i => v.map (Prod.mk i)) =
      v.length ^ 2 * invCount p l := by
  have hlen (l : List α) :
      ((l.flatMap fun i => v.map (Prod.mk i)).filter fun i => p i.1).length =
        v.length * (l.filter fun i => p i).length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_map]
      by_cases hi : p i <;> simp [hi, Function.comp_def]
      ring
  have happ (i : α) (w : List β) (t : List (α × β)) :
      invCount (fun i : α × β => p i.1) (w.map (Prod.mk i) ++ t) =
        (if p i then 0 else w.length * (t.filter fun j => p j.1).length) +
          invCount (fun i : α × β => p i.1) t := by
    induction w with
    | nil => simp
    | cons z w ih =>
      rw [List.map_cons, List.cons_append, invCount, ih, List.filter_append,
        List.length_append, List.filter_map]
      by_cases hi : p i <;> simp [hi, Function.comp_def]
      ring
  induction l with
  | nil => simp [invCount]
  | cons i l ih =>
    rw [List.flatMap_cons, happ, hlen, ih, invCount]
    split <;> ring

theorem invCount_ordered [LinearOrder α] (l : List α) (hl : l.Pairwise (· < ·)) :
    invCount p l = ∑ j ∈ l.toFinset.filter p,
      ((l.toFinset.filter fun i => ¬p i).filter fun i => i < j).card := by
  induction l using List.reverseRecOn with
  | nil => simp [invCount]
  | append_singleton l a ih =>
    obtain ⟨hp,_,ht⟩ := List.pairwise_append.mp hl
    have hlt (j) (hj : j ∈ l.toFinset) := ht j (List.mem_toFinset.mp hj) a (by simp)
    have hn : a ∉ l.toFinset := fun h => (lt_irrefl _) (hlt a h)
    rw [invCount_snoc, ih hp, List.toFinset_append, show [a].toFinset = {a} from by simp,
      Finset.union_comm, Finset.singleton_union]
    by_cases ha : p a
    · rw [Finset.filter_insert, Finset.filter_insert, ite_eq_left ha, ite_eq_right (not_not.mpr ha),
        ite_eq_left ha, Finset.sum_insert (by simp [hn])]
      rw [Finset.filter_true_of_mem (s := l.toFinset.filter fun i => ¬p i)
        (p := fun i => i < a) (fun i hi => hlt i (Finset.mem_filter.mp hi).1), add_comm]
      have he := List.toFinset_card_of_nodup (hp.nodup.filter (fun i => decide (¬p i)))
      simpa [List.toFinset_filter] using congrArg
        (fun k => (∑ j ∈ l.toFinset.filter p,
          ((l.toFinset.filter fun i => ¬p i).filter fun i => i < j).card) + k) he.symm
    · rw [Finset.filter_insert, Finset.filter_insert, ite_eq_right ha, ite_eq_left ha,
        ite_eq_right ha, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.filter_insert, ite_eq_right (hlt j (Finset.mem_filter.mp hj).1).not_gt]

end HTProof.Grassmann

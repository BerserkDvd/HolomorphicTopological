module

public import HTProof.Fields.SurvivorOrders
public import HTProof.Fields.MoveSigns

/-!
# The two Wick reorderings in a nested pairing

Layer F, statement F1. The marked edge ranks are exactly those of
the first matching. The other ranks, on the surviving letters, give
the packing order for the second matching. Their input order is the
order of the quotient vertices, with the marked vertex last.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul
open scoped Classical

variable {n m l k : ℕ} {w : Fin l → Fin (n+1)}

/-- The map `u` with one more element, which goes to the last one. -/
def extendRank (u : Fin m → Fin k) : Fin (m+1) → Fin (k+1) :=
  Fin.lastCases (Fin.last _) (fun j => (u j).castSucc)

/-- If `u` increases, so does its extension. -/
theorem extendRank_strict {u : Fin m → Fin k} (h : StrictMono u) :
    StrictMono (extendRank u) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact fun h' => ((Fin.le_last j).not_gt h').elim
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [extendRank,Fin.castSucc_lt_last]
  · simp [extendRank,h.lt_iff_lt]

theorem grouped_mono (hw : Monotone w) (i j) : grouped w i j ↔ i < j := by
  unfold grouped
  constructor
  · rintro (h|h)
    · exact lt_of_not_ge fun hij => h.not_ge (hw hij)
    · exact h.2
  · intro h
    exact (lt_or_eq_of_le (hw h.le)).imp_right (fun e => ⟨e,h⟩)

variable (B : Finset (Fin (n+1))) (x : Inside w B) (y : Next B x.val)

private def innerRank (i : Fin x.val.val.card) : Fin (joined B x y).val.card :=
  ((graph (joined B x y)).innerEdge B (firstIndex B x y i)).val

private def outerRank (i : Fin y.val.card) : Fin (joined B x y).val.card :=
  ((graph (joined B x y)).outerEdge B (nextIndex B x y i)).val

private theorem first_rank {i : Fin l} {e : Fin x.val.val.card}
    (h : rankOf x.val i = e.castSucc) :
    rankOf (joined B x y) i = (innerRank B x y e).castSucc := by
  rw [rank_fibre] at h ⊢
  rw [innerRank,first_label]
  exact h

private theorem outer_rank (i) :
    rankOf (joined B x y) (freeLabel x.val i) =
      extendRank (outerRank B x y) (rankOf y i) := by
  generalize ht : rankOf y i = t
  revert ht
  refine Fin.lastCases ?_ (fun j hj => ?_) t
  · intro hi
    rw [extendRank, Fin.lastCases_last, Within.rank_last, joined, unused_expand]
    exact Finset.mem_map.mpr ⟨_, (Within.rank_last y i).mp hi, rfl⟩
  · rw [extendRank, Fin.lastCases_castSucc, rank_fibre, outerRank, next_label, ends_embed]
    exact (rank_fibre y j i).mp hj

theorem marked_iff (i) :
    rankOf (joined B x y) i ∈ marked ((graph (joined B x y)).edgeSet B) ↔
      i ∉ unused x.val := by
  constructor
  · intro h hi
    obtain ⟨j,hj,rfl'⟩ := Finset.mem_map.mp h
    have he : label (joined B x y) j ∈ x.val.val := by
      have ht := (cut_inner_mem B (joined B x y) j).mpr hj
      rw [joined_cut] at ht
      exact ht
    exact (Finset.mem_filter.mp hi).2 _ he ((rank_fibre _ j _).mp rfl'.symm)
  · intro hi
    rw [← Within.rank_last] at hi
    obtain ⟨e,he⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [first_rank B x y he.symm,mem_marked]
    exact ((graph (joined B x y)).innerEdge B (firstIndex B x y e)).prop

theorem pack_first (hw : Monotone w) :
    pack (fun i => rankOf (joined B x y) i ∈ marked ((graph (joined B x y)).edgeSet B))
      (grouped w) (grouped (rankOf (joined B x y))) = grouped (rankOf x.val) := by
  funext i j
  apply propext
  simp only [pack,marked_iff, ← Within.rank_last,not_not,grouped_mono hw]
  have hm : StrictMono (innerRank B x y) := fun _ _ h =>
    ((graph (joined B x y)).innerEdge B).strictMono ((firstIndex B x y).strictMono h)
  by_cases hi : rankOf x.val i = Fin.last _
  · by_cases hj : rankOf x.val j = Fin.last _
    · simp [hi,hj,grouped]
    · simp [hi,hj,grouped, (Fin.le_last (rankOf x.val j)).not_gt, Ne.symm hj]
  · obtain ⟨a,ha⟩ := Fin.eq_castSucc_of_ne_last hi
    by_cases hj : rankOf x.val j = Fin.last _
    · simp [grouped,ha.symm,hj,Fin.castSucc_lt_last]
    · obtain ⟨b,hb⟩ := Fin.eq_castSucc_of_ne_last hj
      simp [grouped, first_rank B x y ha.symm, first_rank B x y hb.symm, ha.symm,hb.symm,
        hm.lt_iff_lt,hm.injective.eq_iff]

theorem pack_second (i j) :
    grouped (rankOf (joined B x y)) (freeLabel x.val i) (freeLabel x.val j) ↔
      grouped (rankOf y) i j := by
  have hm : StrictMono (outerRank B x y) := fun _ _ h =>
    ((graph (joined B x y)).outerEdge B).strictMono ((nextIndex B x y).strictMono h)
  have h := extendRank_strict hm
  simp [grouped,outer_rank,h.lt_iff_lt,h.injective.eq_iff]

theorem input_second (hw : Monotone w) (i j) :
    front (fun i => w i ∉ B) (grouped w) (freeLabel x.val i) (freeLabel x.val j) ↔
      grouped (collapse B ∘ freeOwner x.val) i j := by
  let u := freeLabel x.val
  have hm := hw.comp u.monotone
  have he := grouped_mono hm i j
  simp only [grouped,Function.comp_apply,u] at he
  simp only [front,(freeLabel x.val).lt_iff_lt,grouped,Function.comp_apply,freeOwner]
  by_cases hi : w (freeLabel x.val i) ∈ B <;> by_cases hj : w (freeLabel x.val j) ∈ B
  · simp [hi,hj,collapse,he]
  · simp [hi,hj,collapse,(Fin.castSucc_lt_last _).not_gt,(Fin.castSucc_lt_last _).ne.symm]
  · simp [hi,hj,collapse,Fin.castSucc_lt_last]
  · simp [hi,hj,collapse,Subtype.ext_iff,he]

end HTProof.Pairing
end

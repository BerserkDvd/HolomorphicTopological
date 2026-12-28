module

public import HTProof.Fields.ReindexMatching
public import HTProof.Fields.MoveSigns

/-!
# The signs of reindexing an interleaved word

Layer F, statement F1. A reordering of blocks and a reordering within
each block give independent signs. For the packed word these are the
permutation of the edges, the individual pair reversals and the
reordering of the free letters. For the source they are the Koszul
signs within each input word.
-/

@[expose] public section

namespace HTProof.Pairing

open Koszul
open scoped Classical

variable {l n m d : ℕ} {w w' : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

noncomputable def withinSign (s : Finset (Fin l)) (r : Fin l → Fin m)
    (π : Equiv.Perm (Fin l)) :=
  ∏ v, letterSign (s.filter fun i => r i = v) π

theorem withinSign_eq (s : Finset (Fin l)) (r : Fin l → Fin m) (π : Equiv.Perm (Fin l)) :
    withinSign s r π = ∏ i ∈ s, ∏ j ∈ s,
      if r i = r j ∧ i < j ∧ π j < π i then (-1 : ℂ) else 1 := by
  rw [← Finset.prod_fiberwise s r, withinSign]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [letterSign_eq]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [(Finset.mem_filter.mp hi).2]
  by_cases he : r j = v <;> simp [he,Ne.symm]

theorem withinSign_stable (s : Finset (Fin l)) {r : Fin l → Fin m}
    (h : ∀ i j, r i = r j → i < j → π i < π j) : withinSign s r π = 1 := by
  rw [withinSign_eq]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  exact ite_eq_right fun hh => (h _ _ hh.1 hh.2.1).not_gt hh.2.2

namespace Reindex

variable (h : Reindex w w' π) (p : Matching w)

include h in
theorem source_sign (s : Finset (Fin l)) :
    signs s (grouped w) (pull π (grouped w')) = withinSign s w π := by
  rw [withinSign_eq, signs_cross s (grouped w) (pull π (grouped w'))
    (by simp [grouped]) (fun _ _ h => grouped_rev h _)
    (fun _ _ hij => grouped_rev (π.injective.ne hij) w')]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [cross,pull,grouped,h.owner]
  split_ifs <;> first | rfl | omega

open Within in
theorem rank_move (i : Fin l) :
    rankOf (h.move p) (π i) = rankMap (h.edges p) (rankOf p i) := by
  rw [rankOf,h.places_move,rankOf]
  rcases places p i with e|e|e
  · by_cases he : e ∈ turned π p <;> simp [swapEnds,he,moveSlots,rankMap]
  · by_cases he : e ∈ turned π p <;> simp [swapEnds,he,moveSlots,rankMap]
  · simp [swapEnds,moveSlots,rankMap]

open Within in
theorem packed_sign {s : Finset (Fin l)} (he : EdgeParity s (rankOf p) d) :
    signs s (grouped (rankOf p)) (pull π (grouped (rankOf (h.move p)))) =
      edgeOrder (h.edges p) d * withinSign s (rankOf p) π := by
  rw [signs_cross s (grouped (rankOf p)) (pull π (grouped (rankOf (h.move p))))
    (by simp [grouped]) (fun _ _ hij => grouped_rev hij _)
    (fun _ _ hij => grouped_rev (π.injective.ne hij) (rankOf (h.move p))),
    ← sign_edges he, withinSign_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [cross, pull, grouped, h.rank_move, edgeCross, (rankMap_inj _).eq_iff]
  by_cases hij : rankOf p i = rankOf p j
  · simp [hij]
  · simp [hij,Ne.symm hij]

theorem within_packed (s : Finset (Fin l)) :
    withinSign s (rankOf p) π =
      (∏ i, letterSign (s ∩ ends (label p i)) π) * letterSign (freeOdd p s) (h.free p) := by
  rw [withinSign, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have he : s.filter (fun j => rankOf p j = i.castSucc) = s ∩ ends (label p i) := by
      ext j
      rw [Finset.mem_filter,rank_fibre,Finset.mem_inter]
    rw [he]
  · have he : s.filter (fun j => rankOf p j = Fin.last _) = s ∩ unused p := by
      ext j
      rw [Finset.mem_filter,Within.rank_last,Finset.mem_inter]
    rw [he, ← Within.freeOdd_map, letterSign_eq, letterSign_eq]
    simp only [Finset.prod_map, show ∀ i, (freeLabel p).toEmbedding i = freeLabel p i from
      fun _ => rfl, (freeLabel p).lt_iff_lt, ← h.free_apply, (freeLabel (h.move p)).lt_iff_lt]

end Reindex

theorem letterSign_pair (s : Finset (Fin l)) (π : Equiv.Perm (Fin l))
    {i j : Fin l} (hij : i < j) :
    letterSign (s ∩ {i,j}) π =
      if π j < π i ∧ i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1 := by
  rw [letterSign_eq,Finset.inter_comm,Finset.inter_insert,Finset.singleton_inter]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [hi,hj,hij.ne,hij,hij.not_gt]

end HTProof.Pairing

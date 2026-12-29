module

public import HTProof.Fields.KoszulBlocks
public import HTProof.Universal.IntrinsicShuffle

/-!
# The Koszul sign for moving some of the pairs to the front

Layer F, for statement D8 of `SPEC.md`, section 7. No field appears here. Letters are arranged in
pairs, in the order of the edges of a graph, and the remaining letters come last. With a defect the
numbers of odd letters in two pairs can have different parities, since the propagators of bulk edges
and of defect edges have different degrees. Let `d i` have the parity of the number of odd letters
in the pair `i`.

* `edge_shuffle`: moving the pairs in the set `S` in front of the other letters gives the sign
  `(-1)^(crossings S d (List.finRange m))`. The exponent is the sum of `d i * d j` over the edges
  `i < j` with `i` not in `S` and `j` in `S`.
* `weighted_shuffle` writes this sign as a product over the pairs of edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Koszul
open Graph.Defect.Intrinsic
open scoped Classical
variable {n m l : ℕ}

/-- The sign `(-1)^(crossings S d L)` as a product over the pairs of entries of the increasing list
`L`. -/
theorem weighted_shuffle (S : Finset (Fin m)) (d : Fin m → ℕ)
    (L : List (Fin m)) (hL : L.Pairwise (· < ·)) :
    (-1 : ℂ)^(crossings S d L) =
      ∏ i ∈ L.toFinset, ∏ j ∈ L.toFinset, crossFactor S i j ^ (d i * d j) := by
  induction L with
  | nil => simp [crossings]
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp hL
    have hn : a ∉ L.toFinset := fun h => lt_irrefl _ (ha a (List.mem_toFinset.mp h))
    have h₀ : (∏ j ∈ insert a L.toFinset, crossFactor S a j ^ (d a * d j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp [crossFactor]
      · simp [crossFactor,(ha j (List.mem_toFinset.mp hj)).not_gt]
    rw [crossings,pow_add,ih hL,List.toFinset_cons,Finset.prod_insert hn,h₀,one_mul]
    simp only [Finset.prod_insert hn,Finset.prod_mul_distrib]
    congr 1
    by_cases h : a ∈ S
    · simp [h,crossFactor]
    have hn₁ : L.Nodup := hL.imp (fun h => ne_of_lt h)
    rw [ite_eq_right h,pow_mul,← List.sum_toFinset d (hn₁.filter (fun i => decide (i ∈ S))),
      ← Finset.prod_pow_eq_pow_sum,List.toFinset_filter,Finset.prod_filter]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hai := ha i (List.mem_toFinset.mp hi)
    by_cases hs : i ∈ S <;> simp [crossFactor,hs,h,hai,← pow_mul,mul_comm]

/-- **The sign for moving the pairs in `S` to the front.** The odd letters are the elements of `σ`.
The letter `i` belongs to the pair `e i`, and the last value of `e` stands for the remaining
letters. -/
theorem edge_shuffle {σ : Finset (Fin l)} {e : Fin l → Fin (m+1)} {d : Fin m → ℕ}
    (he : ∀ i, (-1 : ℂ)^(count σ e i.castSucc) = (-1 : ℂ)^(d i)) (S : Finset (Fin m)) :
    signs σ (grouped e) (front (fun i => e i ∈ marked S) (grouped e)) =
      (-1 : ℂ)^(crossings S d (List.finRange m)) := by
  rw [signs_front,weighted_shuffle _ _ _ (List.sortedLT_finRange _).pairwise,
    show (List.finRange m).toFinset = Finset.univ by ext; simp,Fin.prod_univ_castSucc]
  have ht (j) : crossFactor (marked S) (Fin.last m) j = 1 := by simp [crossFactor]
  simp only [ht,one_pow,Finset.prod_const_one,mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hb : crossFactor (marked S) i.castSucc (Fin.last m) = 1 := by
    simp [crossFactor,(Fin.castSucc_lt_last i).not_gt]
  rw [hb,one_pow,mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [crossFactor,mem_marked,Fin.castSucc_lt_castSucc_iff]
  split
  · exact parity_mul (he i) (he j)
  · simp

end HTProof.Pairing.Koszul
end

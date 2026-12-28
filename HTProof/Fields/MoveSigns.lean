module

public import HTProof.Fields.MoveMatching
public import HTProof.Fields.GradedProduct

/-!
# The three signs in a permutation of the letters

Layer F, statements F1 and F2. Compare the input orders and the
orders after packing the pairs. The sign after packing is the
product of the sign on the edge blocks and that on the unpaired
letters. No pair has its two ends on the same input.
-/

@[expose] public section

namespace HTProof.Pairing

open Koszul
open scoped Classical

variable {l n m m' d : ℕ} {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}

def pull (π : Equiv.Perm (Fin l)) (a : Order l) : Order l := fun i j => a (π i) (π j)

noncomputable def cross (a b : Order l) (i j : Fin l) : ℂ :=
  if a i j ∧ b j i then -1 else 1

theorem grouped_rev {i j : Fin l} (h : i ≠ j) (r : Fin l → Fin m) :
    grouped r j i ↔ ¬grouped r i j := by
  unfold grouped
  omega

theorem signs_cross (s : Finset (Fin l)) (a b : Order l)
    (ha : ∀ i, ¬a i i) (ha' : ∀ i j, i ≠ j → (a j i ↔ ¬a i j))
    (hb' : ∀ i j, i ≠ j → (b j i ↔ ¬b i j)) :
    signs s a b = ∏ i ∈ s, ∏ j ∈ s, cross a b i j := by
  rw [← triangles s (cross a b) (by simp [cross, ha]), signs]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h, cross, ha' i j h.ne, hb' i j h.ne]
    by_cases h₁ : a i j <;> by_cases h₂ : b i j <;> simp [Koszul.flip,h₁,h₂]
  · simp [h]

theorem signs_pull (s : Finset (Fin l)) (π : Equiv.Perm (Fin l)) (a : Fin l → Fin n)
    (b : Fin l → Fin m) :
    signs (s.map π.toEmbedding) (grouped a) (grouped b) =
      signs s (pull π (grouped a)) (pull π (grouped b)) := by
  rw [signs_cross _ _ _ (by simp [grouped]) (fun _ _ h => grouped_rev h _)
    (fun _ _ h => grouped_rev h _),
    signs_cross _ (pull π (grouped a)) (pull π (grouped b)) (by simp [pull,grouped]) (fun _ _ h => grouped_rev (π.injective.ne h) a)
      (fun _ _ h => grouped_rev (π.injective.ne h) b)]
  simp only [Finset.prod_map, Equiv.toEmbedding_apply]
  rfl

theorem letterSign_eq (s : Finset (Fin l)) (τ : Fin l ≃ Fin m) :
    letterSign s τ = ∏ i ∈ s, ∏ j ∈ s,
      if i < j ∧ τ j < τ i then (-1 : ℂ) else 1 := by
  unfold letterSign
  rw [← Finset.univ_inter s, ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp only [Finset.univ_inter, ite_eq_left hi]
    conv_rhs => rw [← Finset.univ_inter s, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s <;> by_cases h : i < j <;> simp [hi,hj,h]
  · simp [hi]

namespace Within

variable (h : Within w π) (p : Matching w)

include h in
theorem input_sign (s : Finset (Fin l)) :
    signs s (grouped w) (pull π (grouped w)) = letterSign s π := by
  rw [letterSign_eq, signs_cross _ (grouped w) (pull π (grouped w)) (by simp [grouped]) (fun _ _ h => grouped_rev h _)
    (fun _ _ h => grouped_rev (π.injective.ne h) w)]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases he : w i = w j
  · simp [cross, pull, grouped, h.owner, he]
  · simp only [cross, pull, grouped, h.owner, he, Ne.symm he, h.across _ _ (Ne.symm he)]
    have ho (a b : Fin l) : ¬ (a < b ∧ b < a) := fun hh => hh.1.not_gt hh.2
    have hv (a b : Fin (n+1)) : ¬ (a < b ∧ b < a) := fun hh => hh.1.not_gt hh.2
    simp only [false_and, or_false, ho, hv, ↓reduceIte]

def rankMap (σ : Fin m ≃ Fin m') : Fin (m+1) → Fin (m'+1) :=
  Fin.lastCases (Fin.last _) (fun i => (σ i).castSucc)

private theorem move_rank (i) :
    rankOf (h.move p) (π i) = rankMap (h.edges p) (rankOf p i) := by
  rw [rankOf, h.move_places, rankOf]
  rcases places p i with e|e|e <;> simp [moveSlots, rankMap]

noncomputable def edgeCross (σ : Fin m ≃ Fin m') (i j : Fin (m+1)) : ℂ :=
  if i < j ∧ rankMap σ j < rankMap σ i then -1 else 1

theorem sign_edges {r : Fin l → Fin (m+1)} {s : Finset (Fin l)}
    (he : EdgeParity s r d) (σ : Fin m ≃ Fin m') :
    (∏ i ∈ s, ∏ j ∈ s, edgeCross σ (r i) (r j)) = edgeOrder σ d := by
  rw [fibres, edgeOrder, Finset.prod_comm (f := fun i j => inversion σ i j ^ (d-1)),
    Fin.prod_univ_castSucc]
  have ht (j) : edgeCross σ (Fin.last _) j = 1 := by simp [edgeCross, (Fin.le_last j).not_gt]
  simp only [ht, one_pow, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hb : edgeCross σ i.castSucc (Fin.last _) = 1 := by simp [edgeCross, rankMap, (Fin.le_last (σ i).castSucc).not_gt]
  rw [hb, one_pow, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hne := σ.injective.ne hij.ne
    rcases lt_or_gt_of_ne hne with hu | hu
    · simp [edgeCross, rankMap, inversion, hij, hu, hu.not_gt]
    · simp only [edgeCross, rankMap, inversion, Fin.lastCases_castSucc,
        Fin.castSucc_lt_castSucc_iff, hij, hu, hu.not_gt, and_self, ↓reduceIte]
      rw [parity_mul (he i) (he j)]
      simpa using square_sign (d-1) 1
  · simp [edgeCross, inversion, hij]

theorem rankMap_inj (σ : Fin m ≃ Fin m') : Function.Injective (rankMap σ) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [rankMap, (Fin.castSucc_lt_last _).ne.symm]

theorem rank_last (i : Fin l) :
    rankOf p i = Fin.last _ ↔ i ∈ unused p := by
  rw [unused, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · intro hi e he
    obtain ⟨j,rfl⟩ := label_surj p e he
    rw [← rank_fibre, hi]
    exact (Fin.castSucc_lt_last j).ne.symm
  · intro hi
    generalize hu : rankOf p i = u
    revert hu
    refine Fin.lastCases (fun _ => rfl) (fun j hj => ?_) u
    exact (hi _ (label_mem p j) ((rank_fibre p j i).mp hj)).elim

private theorem same_pair {i j : Fin l} (hij : i ≠ j) {a : Fin p.val.card}
    (hi : rankOf p i = a.castSucc) (hj : rankOf p j = a.castSucc) : w i ≠ w j := by
  rw [rank_fibre, ends, Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hs := p.prop.separate _ (label_mem p a)
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | contradiction | exact hs | exact hs.symm

private noncomputable def freeCross (π : Equiv.Perm (Fin l)) (i j : Fin l) : ℂ :=
  if i ∈ unused p ∧ j ∈ unused p ∧ i < j ∧ π j < π i then -1 else 1

private theorem split_cross (i j : Fin l) :
    cross (grouped (rankOf p)) (pull π (grouped (rankOf (h.move p)))) i j =
    edgeCross (h.edges p) (rankOf p i) (rankOf p j) * freeCross p π i j := by
  simp only [cross, pull, grouped, h.move_rank, edgeCross, freeCross, ← rank_last,
    (rankMap_inj _).eq_iff]
  by_cases he : rankOf p i = rankOf p j
  · by_cases hf : rankOf p j = Fin.last _
    · simp [he,hf]
    · have hor : ¬(i < j ∧ π j < π i) := by
        rintro ⟨hij,hji⟩
        obtain ⟨a,ha⟩ := Fin.eq_castSucc_of_ne_last hf
        have hw := same_pair p hij.ne (he.trans ha.symm) ha.symm
        exact hij.not_gt ((h.across _ _ hw.symm).mp hji)
      simp [he,hf,hor]
  · have hf : ¬(rankOf p i = Fin.last _ ∧ rankOf p j = Fin.last _) :=
      fun hh => he (hh.1.trans hh.2.symm)
    simp [he,Ne.symm he,← and_assoc,hf]

end Within

noncomputable def freeOdd (p : Matching w) (s : Finset (Fin l)) :=
  Finset.univ.filter fun i => freeLabel p i ∈ s

namespace Within

variable (h : Within w π) (p : Matching w)

theorem freeOdd_map (s : Finset (Fin l)) :
    (freeOdd p s).map (freeLabel p).toEmbedding = s ∩ unused p := by
  ext i
  rw [Finset.mem_inter, Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(Finset.mem_filter.mp hj).2,(unused p).orderEmbOfFin_mem rfl j⟩
  · rintro ⟨hs,hu⟩
    obtain ⟨j,hj⟩ := ((unused p).orderIsoOfFin rfl).surjective ⟨i,hu⟩
    have he : freeLabel p j = i := congrArg Subtype.val hj
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hs⟩,he⟩

private theorem sign_free (s : Finset (Fin l)) :
    (∏ i ∈ s, ∏ j ∈ s, freeCross p π i j) = letterSign (freeOdd p s) (h.free p) := by
  let b (i j : Fin l) : ℂ := if i < j ∧ π j < π i then -1 else 1
  calc
    _ = ∏ i ∈ s ∩ unused p, ∏ j ∈ s ∩ unused p, b i j := by
      rw [← Finset.prod_ite_mem]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ unused p
      · rw [ite_eq_left hi, ← Finset.prod_ite_mem]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j ∈ unused p <;> simp [freeCross,b,hi,hj]
      · simp [freeCross,hi]
    _ = _ := by
      rw [← freeOdd_map, letterSign_eq]
      simp only [Finset.prod_map, show ∀ i, (freeLabel p).toEmbedding i = freeLabel p i from fun _ => rfl, b, (freeLabel p).lt_iff_lt,
        ← h.free_apply, (freeLabel (h.move p)).lt_iff_lt]

theorem packed_sign {s : Finset (Fin l)} (he : EdgeParity s (rankOf p) d) :
    signs s (grouped (rankOf p)) (pull π (grouped (rankOf (h.move p)))) =
      edgeOrder (h.edges p) d * letterSign (freeOdd p s) (h.free p) := by
  rw [signs_cross s (grouped (rankOf p)) (pull π (grouped (rankOf (h.move p))))
    (by simp [grouped]) (fun _ _ h => grouped_rev h _)
    (fun _ _ hij => grouped_rev (π.injective.ne hij) (rankOf (h.move p)))]
  simp only [h.split_cross, Finset.prod_mul_distrib, sign_edges he, h.sign_free]

end Within

end HTProof.Pairing

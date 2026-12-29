module

public import HTProof.Fields.ReindexSigns

/-!
# The sign of a permutation of pairs of letters with different parities

Layer F, for statement D8 of `SPEC.md`, section 7. The Wick factor of a matching contains the sign
for sorting the letters: first the pairs, in the order of the edges, and then the letters which are
not paired. If the letters are permuted within their vertices, the edges get other numbers, and this
sign changes. In a theory with a defect the pairs can have different parities, because the
propagators of the bulk and of the defect have different degrees.

* `weightedOrder e d` is the sign of the renumbering `e` of the pairs if the pair `i` has the degree
  `d i`: the product of `(-1)^(d i * d j)` over all `i < j` whose order is reversed.
* `wick_order`: let a permutation of the letters preserve their vertices and the order of any two
  letters at different vertices. Then the Wick factor is multiplied by the signs of the permutations
  of the odd letters at each vertex, of the pairs (`weightedOrder`), and of the odd letters which
  are not paired.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Graph TensorProduct MvPolynomial Koszul
set_option maxHeartbeats 900000
variable {ι κ R : Type} {n m m' k k' l h t r s : ℕ}

open Within

/-- The sign of the renumbering `e` of `m` elements of the degrees `d i`: the product of
`(-1)^(d i * d j)` over all `i < j` with `e j < e i`. -/
def weightedOrder (e : Fin m ≃ Fin m') (d : Fin m → ℕ) : ℂ :=
  ∏ i, ∏ j, if i < j ∧ e j < e i then (-1 : ℂ)^(d i * d j) else 1

/-- Let the letter `i` be in the block `b i`. If the blocks are permuted by `e` and the last block
stays the last one, the product of the signs of all pairs of odd letters is `weightedOrder e d`.
Here `d i` has the parity of the number of the odd letters in the block `i`. -/
theorem weighted_edges {b : Fin l → Fin (m+1)} {σ : Finset (Fin l)}
    {d : Fin m → ℕ} (he : ∀ i, (-1 : ℂ)^(count σ b i.castSucc) = (-1 : ℂ)^(d i))
    (e : Fin m ≃ Fin m') :
    (∏ i ∈ σ, ∏ j ∈ σ, edgeCross e (b i) (b j)) = weightedOrder e d := by
  rw [fibres,weightedOrder,Fin.prod_univ_castSucc]
  have ht (j) : edgeCross e (Fin.last _) j = 1 := by simp [edgeCross,(Fin.le_last j).not_gt]
  simp only [ht,one_pow,Finset.prod_const_one,mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hb : edgeCross e i.castSucc (Fin.last _) = 1 := by
    simp [edgeCross,rankMap,(Fin.le_last (e i).castSucc).not_gt]
  rw [hb,one_pow,mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [edgeCross,rankMap,Fin.lastCases_castSucc,Fin.castSucc_lt_castSucc_iff]
  split
  · exact parity_mul (he i) (he j)
  · simp

variable {w : Fin l → Fin (n+1)} {π : Equiv.Perm (Fin l)}
  (u : Reindex w w π) (p : Matching w) {σ : Finset (Fin l)} {d : Fin p.val.card → ℕ}

/-- The sign for sorting the odd letters from the order of the pairs of `p` to that of the pairs
after the permutation `π` of the letters: the sign of the renumbering of the pairs times those of
the permutations within the pairs and among the letters which are not paired. The number of the odd
letters in the pair `i` has the parity of `d i`. -/
theorem packed_order (he : ∀ i, (-1 : ℂ)^(count σ (rankOf p) i.castSucc) = (-1 : ℂ)^(d i)) :
    signs σ (grouped (rankOf p)) (Pairing.pull π (grouped (rankOf (u.move p)))) =
      weightedOrder (u.edges p) d * withinSign σ (rankOf p) π := by
  rw [signs_cross σ (grouped (rankOf p)) (Pairing.pull π (grouped (rankOf (u.move p))))
    (by simp [grouped]) (fun _ _ hij => grouped_rev hij _)
    (fun _ _ hij => grouped_rev (π.injective.ne hij) (rankOf (u.move p))),
    ← weighted_edges he,withinSign_eq,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [cross,Pairing.pull,grouped,u.rank_move,edgeCross,(rankMap_inj _).eq_iff]
  by_cases hij : rankOf p i = rankOf p j
  · simp [hij]
  · simp [hij,Ne.symm hij]

/-- **The Wick factor after a permutation of the letters within their vertices.** It is multiplied
by the signs of the permutations of the odd letters at each vertex, of the pairs, and of the odd
letters which are not paired. It is assumed that the product of the pairings does not change and
that the number of the odd letters in the pair `i` has the parity of `d i`. -/
theorem wick_order (hv : Within w π) (η η' : Edge l → ℂ)
    (hp : ∏ e ∈ (u.move p).val, η' e = ∏ e ∈ p.val, η e)
    (he : (∏ e ∈ p.val, η e) ≠ 0 →
      ∀ i, (-1 : ℂ)^(count σ (rankOf p) i.castSucc) = (-1 : ℂ)^(d i)) :
    wickFactor (σ.map π.toEmbedding) η' (u.move p) =
      withinSign σ w π * wickFactor σ η p *
        (weightedOrder (u.edges p) d * letterSign (freeOdd p σ) (u.free p)) := by
  rw [wickFactor,wickFactor,hp,signs_pull]
  by_cases hz : ∏ e ∈ p.val, η e = 0
  · simp [hz]
  have hs := u.source_sign σ
  rw [signs_symm] at hs
  rw [← hs,← mul_assoc (signs σ (Pairing.pull π (grouped w)) (grouped w)),signs_trans]
  have hk := packed_order u p (he hz)
  have ht (i) : letterSign (σ ∩ ends (label p i)) π = 1 := by
    have ho := p.prop.ordered _ (label_mem p i)
    have ha := (hv.across _ _ (p.prop.separate _ (label_mem p i))).mpr ho
    rw [ends,letterSign_pair σ π ho]
    simp [ha.not_gt]
  rw [u.within_packed] at hk
  simp only [ht,Finset.prod_const_one,one_mul] at hk
  rw [← signs_trans _ _ (grouped (rankOf p)) _,hk]
  ring

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

module

public import HTProof.Fields.KoszulSigns
public import HTProof.Fields.WickSigns

/-!
# Signs for words with odd coefficients

Layer F, for statements F1 (section 4) and D1 (section 5) of `SPEC.md`. In a coupling a word and its
coefficient can both be odd. Only their total parity, that of `d = H+T`, is fixed (`TotalParity`).
So the sign of moving words past each other depends on the parities of the words.

* `wick_mixed`: the sign of two successive contractions, first of the pairs with both letters at the
  vertices in a set `B` and then of the other pairs, compared with the sign for all pairs at once.
  The words which are not in `B` are moved past the inner pairs, and this gives a sign which depends
  on the parities of their coefficients.
* `output_degree`: the parity of the output of the inner contraction and of its coefficients, if the
  graph of the inner pairs is a Laman graph.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open Graph
open scoped Classical

variable {l n m d : ℕ}

/-- The parities `f i` of the words and `t i` of their coefficients add up to the parity of `d` for
every `i`. -/
def TotalParity (f t : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ i, (-1 : ℂ)^(f i + t i) = (-1 : ℂ)^d

variable {f t : Fin n → ℕ} (B : Finset (Fin n))

/-- The total parity of the words in `B` and of their coefficients is that of `d` times the number
of the words. -/
theorem total_pow (hp : TotalParity f t d) :
    (-1 : ℂ)^((∑ i ∈ B, f i) + ∑ i ∈ B, t i) = (-1 : ℂ)^(d * B.card) := by
  rw [← Finset.sum_add_distrib,← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ => hp i

/-- The sign of moving the words in the set `A` to the front, where the word `i` has the parity
`f i`. -/
def vertexShuffle (f : Fin n → ℕ) (A : Finset (Fin n)) :=
  ∏ i, ∏ j, crossFactor A i j ^ (f i * f j)

/-- The square of the sign `vertexShuffle` is one. -/
theorem vertexShuffle_sq (f : Fin n → ℕ) :
    vertexShuffle f B * vertexShuffle f B = 1 := by
  rw [vertexShuffle,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← mul_pow]
  unfold crossFactor
  split <;> simp

/-- The parity of the number of the odd letters at the vertices in `B` is the sum of the parities at
these vertices. -/
theorem field_pow (s : Finset (Fin l)) (w : Fin l → Fin n) :
    (-1 : ℂ) ^ (s.filter fun i => w i ∈ B).card = (-1 : ℂ) ^ ∑ i ∈ B, count s w i := by
  rw [fibres_pow,Finset.prod_pow_eq_pow_sum]

variable {s : Finset (Fin l)} {w : Fin l → Fin n} {e : Fin l → Fin (m+1)}
  (E : Finset (Fin m))

/-- The number of the odd letters in the pairs in `E` has the parity of `(d-1)` times the number of
the pairs. -/
theorem paired_pow (he : EdgeParity s e d) :
    (-1 : ℂ) ^ (s.filter fun i => e i ∈ marked E).card = (-1 : ℂ)^((d-1)*E.card) := by
  rw [fibres_pow,marked,Finset.prod_map]
  unfold EdgeParity at he
  simp only [Fin.coe_castSuccEmb,he,Finset.prod_const,pow_mul]

/-- The sign of moving the pairs in `E` past the words in `B` can be computed with the parities of
the coefficients of these words. -/
theorem spectator_mixed (hp : TotalParity (count s w) t d) (he : EdgeParity s e d) :
    (∏ i ∈ s, ∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      interchange (∑ i ∈ B, t i) ((d-1)*E.card) := by
  have hh (i) : (∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      if e i ∈ marked E then (-1 : ℂ)^(s.filter fun j => w j ∈ B).card else 1 := by
    by_cases h : e i ∈ marked E
    · simp only [h,true_and,ite_true,← Finset.prod_filter,Finset.prod_const]
    · simp [h]
  simp only [hh,← Finset.prod_filter,Finset.prod_const]
  rw [← pow_mul,parity_mul (field_pow B s w) (paired_pow E he)]
  have h := parity_mul (total_pow B hp) (rfl : (-1 : ℂ)^((d-1)*E.card) = _)
  rw [add_mul,pow_add,show d * B.card * ((d-1)*E.card) =
      d*(d-1)*(B.card*E.card) by ring,((Nat.even_mul_pred_self d).mul_right _).neg_one_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) (h.trans (negOne_sq _).symm)

/-- **The sign of two successive contractions for words with odd coefficients.** Let the parities of
each word and its coefficient add up to that of `d`, and let the number of the odd letters in each
pair have the parity of `d-1`. Let the pairs in `E` have both letters at the vertices in `B`. Take
the sign `nestedSigns` of the contraction of these pairs and then of the others, times the sign of
moving the pairs in `E` past the coefficients of the words which are not in `B`. This is the product
of three signs: that of moving the words which are not in `B` to the front, that of all pairs at
once, and that of sorting the pairs into those in `E` and the others. -/
theorem wick_mixed (hp : TotalParity (count s w) t d) (he : EdgeParity s e d)
    (h : ∀ i, e i ∈ marked E → w i ∈ B) :
    nestedSigns s w e B E * interchange (∑ i ∈ Bᶜ, t i) ((d-1)*E.card) =
      vertexShuffle (count s w) Bᶜ * signs s (grouped w) (grouped e) *
        shuffleSign (d-1) E Eᶜ := by
  have ht := split s (fun i => w i ∈ B) (fun i => e i ∈ marked E) h (grouped w) (grouped e)
  have hs := spectator_mixed Bᶜ E hp he
  simp only [Finset.mem_compl] at hs
  rw [hs] at ht
  have hv := signs_front s w Bᶜ
  simp only [Finset.mem_compl] at hv
  rw [nestedSigns,← ht,vertexShuffle,← hv,← edge_sign he E,
    signs_symm s (grouped w) (front _ _),signs_trans,signs_trans]

/-- For a Laman graph on the vertices in `B` the number of the edges is determined by the number of
the vertices. -/
theorem inner_degree {H T : ℕ} (G : Graph n m) (hd : 0 < H+T)
    (hl : (G.induced B).Laman H T) :
    (H+T)*B.card = (H+T-1)*(G.edgeSet B).card + (H+T+1) := by
  have h := (G.tau_induced_univ B (H := H) (T := T)).symm.trans hl.1
  rw [tau,← edgeSet_card] at h
  zify [hd]
  push_cast at h
  linarith

/-- **The parity of the output of a contraction** along a Laman graph on the vertices in `B`. The
sum of the parities of the words in `B`, of the parities of their coefficients and of `H+T+1` is the
parity of `H+T-1` times the number of edges, that is, of the number of the odd letters which are
contracted. So the output has the total parity of `H+T+1`. -/
theorem output_degree {H T : ℕ} (G : Graph n m) (hd : 0 < H+T)
    (hl : (G.induced B).Laman H T) (hp : TotalParity f t (H+T)) :
    (-1 : ℂ)^((∑ i ∈ B, f i) + (H+T+1 + ∑ i ∈ B, t i)) =
      (-1 : ℂ)^((H+T-1)*(G.edgeSet B).card) := by
  rw [add_comm (H+T+1),← add_assoc,pow_add,total_pow B hp,inner_degree B G hd hl,
    pow_add,mul_assoc,negOne_sq,mul_one]

end HTProof.Pairing.Koszul
end

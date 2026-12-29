module

public import HTProof.Fields.DefectFactor
public import HTProof.Fields.IntrinsicColor
public import HTProof.Fields.IntrinsicEdgeShuffle
public import HTProof.Universal.IntrinsicShufflePhase

/-!
# The Wick factor of a matching and of its two parts

Layer F, for statement D8 of `SPEC.md`, section 7. Let `C` be a set of vertices. A matching of
letters consists of a matching `x` of letters at the vertices in `C` and a matching `y` of the
letters which remain. If the letters are listed in the order of their vertices, the Wick factor of
the whole matching is the product of those of `x` and `y`, up to signs (`wick_split`). These are the
signs for moving the words at `C` behind the others, for moving the pairs in `C` in front of the
others, and for the exchange of these pairs with the words outside `C`. The pairs can have different
parities `d i`.

In a theory with a defect these are the parities of the propagators. If the product of the pairings
is not zero, a pair has the parity of the dimension of the defect plus one for a defect edge, and
that of the dimension of the bulk plus one for a bulk edge (`rank_degree`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Koszul
open scoped Classical
variable {n m l : ℕ} (B : Finset (Fin n))
variable {s : Finset (Fin l)} {w : Fin l → Fin n} {e : Fin l → Fin (m+1)} (E : Finset (Fin m))

variable {d : Fin m → ℕ}
  (he : ∀ i : Fin m, (-1 : ℂ)^(count s e i.castSucc) = (-1 : ℂ)^(d i))

include he

/-- The number of the odd letters in the pairs of the set `E` has the parity of the sum of their
degrees `d i`. -/
theorem weighted_paired :
    (-1 : ℂ) ^ (s.filter fun i => e i ∈ marked E).card = (-1 : ℂ)^(∑ i ∈ E, d i) := by
  rw [fibres_pow,marked,Finset.prod_map,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => he i

/-- The sign for the exchange of the odd letters in the pairs of the set `E` with the odd letters at
the vertices in `B`. -/
theorem weighted_spectator :
    (∏ i ∈ s, ∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      interchange (∑ i ∈ B, count s w i) (∑ i ∈ E, d i) := by
  have hh (i) : (∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      if e i ∈ marked E then (-1 : ℂ)^(s.filter fun j => w j ∈ B).card else 1 := by
    by_cases h : e i ∈ marked E
    · simp only [h,true_and,ite_true,← Finset.prod_filter,Finset.prod_const]
    · simp [h]
  simp only [hh,← Finset.prod_filter,Finset.prod_const]
  rw [← pow_mul,parity_mul (field_pow B s w) (weighted_paired E he)]
  rfl

/-- The signs for sorting the letters of a matching and of its two parts, if the letters of the
pairs in the set `E` are at the vertices in `B`. -/
theorem weighted_cross (h : ∀ i, e i ∈ marked E → w i ∈ B) :
    nestedSigns s w e B E * interchange (∑ i ∈ Bᶜ, count s w i) (∑ i ∈ E, d i) =
      vertexShuffle (count s w) Bᶜ * signs s (grouped w) (grouped e) *
        (-1 : ℂ)^Graph.Defect.Intrinsic.crossings E d (List.finRange m) := by
  have ht := split s (fun i => w i ∈ B) (fun i => e i ∈ marked E) h (grouped w) (grouped e)
  have hs := weighted_spectator (w := w) Bᶜ E he
  simp only [Finset.mem_compl] at hs
  rw [hs] at ht
  have hv := signs_front s w Bᶜ
  simp only [Finset.mem_compl] at hv
  rw [nestedSigns,← ht,vertexShuffle,← hv,← edge_shuffle he E,
    signs_symm s (grouped w) (front _ _),signs_trans,signs_trans]

end HTProof.Pairing.Koszul

namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul Operator
open scoped Classical

variable {n l h t r s : ℕ} {w : Fin l → Fin (n+1)}
  (C : Finset (Fin (n+1))) (x : Inside w C) (y : Next C x.val)
  (σ : Finset (Fin l)) (η : Edge l → ℂ)

/-- **The Wick factor of a matching which consists of the parts `x` and `y`.** It is the product of
the Wick factors of the two parts, up to the signs for the new order of the words, of the pairs, and
of the words outside `C` and the pairs in `C`. The letters are listed in the order of their
vertices, and the number of the odd letters in the pair `i` has the parity of `d i`. -/
theorem wick_split (hw : Monotone w) {d : Fin (joined C x y).val.card → ℕ}
    (he : (∏ e ∈ (joined C x y).val, η e) ≠ 0 → ∀ i : Fin (joined C x y).val.card,
      (-1 : ℂ)^(count σ (rankOf (joined C x y)) i.castSucc) = (-1 : ℂ)^(d i)) :
    let E := (graph (joined C x y)).edgeSet C
    vertexShuffle (count σ w) Cᶜ * wickFactor σ η (joined C x y) *
      (-1 : ℂ)^Graph.Defect.Intrinsic.crossings E d (List.finRange _) =
      insideFactor C x σ η * wickFactor (freeOdd x.val σ) (freePair η x.val) y *
        interchange (∑ i ∈ Cᶜ, count σ w i) (∑ i ∈ E, d i) := by
  dsimp only
  rw [insideFactor,wickFactor,wickFactor,
    mul_mul_mul_comm (firstSign σ C x),pairs_split C x y η,← survivor_signs σ C x y hw]
  by_cases hz : (∏ e ∈ (joined C x y).val, η e) = 0
  · simp [hz]
  have hh := weighted_cross C _ (he hz) (rank_inside _ C)
  rw [mul_right_comm (nestedSigns _ _ _ _ _),hh]
  ring

variable {ι κ : Type} (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (D : Finset (Fin (n+1))) (a : Fin l → ι ⊕ κ)

/-- **The parity of a pair of letters.** If the product of the pairings is not zero, the number of
the odd letters in the pair `i` has the parity of the dimension of the defect plus one for a defect
edge and that of the dimension of the bulk plus one for a bulk edge. -/
theorem rank_degree (p : Matching w) (hd : 0 < h+t)
    (hne : (∏ e ∈ p.val, pair G A D w a e) ≠ 0) (i : Fin p.val.card) :
    (-1 : ℂ)^(count (oddPlaces (Sum.elim G.odd A.odd) a) (rankOf p) i.castSucc) =
      (-1 : ℂ)^(Graph.Defect.Intrinsic.reduced
        (Graph.Defect.Intrinsic.edgeDegree (colors D w a p) h t r s) i) := by
  have he (S : Finset (Fin l)) :
      (S.filter fun j => rankOf p j = i.castSucc) = S ∩ ends (label p i) := by
    ext j
    rw [Finset.mem_filter,rank_fibre,Finset.mem_inter]
  rw [count,he,pair_parity G A D w a _ ((Finset.prod_ne_zero_iff.mp hne) _ (label_mem p i))]
  simp only [Graph.Defect.Intrinsic.reduced,Graph.Defect.Intrinsic.edgeDegree,colors,
    Finset.mem_filter,Finset.mem_univ,true_and]
  generalize hn : (if intrinsicEdge D w a (label p i) then h+t else h+r+(t+s)) = k
  have hk : 0 < k := by rw [← hn]; split <;> omega
  rw [show k+1 = (k-1)+2 by omega,pow_add]
  simp

end HTProof.Pairing.Defect.Intrinsic
end

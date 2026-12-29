module

public import HTProof.Fields.DefectSigns
public import HTProof.Fields.IntrinsicColor
public import HTProof.Universal.IntrinsicVanish

/-!
# The parity of the letters which remain in a graph with `τ = 0`

Layer F, for statement D8 of `SPEC.md`, section 7. The vector field on the coupling of the defect
has the parity `p+1`, where `p = h+t > 0` is the dimension of the defect. This follows from a count
for the graphs with `τ = 0`, in particular for the tight graphs. The number of odd letters in a pair
has the parity of the degree of the propagator (`edgeDegree`), if the pairing is not zero.

* `degree_count`: in a graph with `τ = 0` and a vertex on the defect the sum of the dimensions of
  all vertices is the sum of the degrees of all propagators plus `p+1`. A vertex has the dimension
  of the bulk or of the defect (`width`).
* `output_parity`: so the remaining letters and the coefficients of all words have together the
  parity `p+1`, if the Wick factor of the matching is not zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Graph Koszul Operator
open Graph.Defect (width width_sum)
variable {ι κ : Type} {n m h t r s l : ℕ}

/-- The degree of the propagator of the edge `i`: `h+t-1` for a defect edge, that is, an edge in
`E`, and `h+r+(t+s)-1` for a bulk edge. In `Graph.Defect.Intrinsic.edgeDegree` one is not
subtracted. -/
def edgeDegree (E : Finset (Fin m)) (h t r s : ℕ) (i : Fin m) :=
  (if i ∈ E then h+t else h+r+(t+s))-1

/-- **The count of dimensions in a graph with `τ = 0`** and a vertex on the defect: the dimensions
of the vertices add up to the degrees of the propagators plus `h+t+1`. -/
theorem degree_count (D : Finset (Fin n)) (B : Graph n m) (E : Finset (Fin m))
    (hd : 0 < h+t) (hm : D.Nonempty)
    (ht : Graph.Defect.Intrinsic.tau D B E Finset.univ h t r s = 0) :
    ∑ i, width D h t r s i = (∑ i, edgeDegree E h t r s i) + (h+t+1) := by
  have he (i) : edgeDegree E h t r s i =
      (h+t-1) + if i ∈ E then 0 else r+s := by
    unfold edgeDegree
    split <;> omega
  have hu : B.edgeSet Finset.univ = Finset.univ := by ext; simp [Graph.mem_edgeList]
  have hE : E.card + Eᶜ.card = m := by simp
  have hD : D.card + Dᶜ.card = n := by simp
  have ha : 1 ≤ D.card := Finset.card_pos.mpr hm
  rw [Graph.Defect.Intrinsic.tau,Graph.Defect.tau,Graph.tau,← edgeSet_card,hu,
    Graph.Defect.loss,Finset.univ_inter,Finset.univ_inter,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,Fintype.card_fin] at ht
  have hc : ∑ i : Fin m, (if i ∈ E then 0 else r+s) = Eᶜ.card * (r+s) := by
    have hv (i : Fin m) : (if i ∈ E then 0 else r+s) = if i ∈ Eᶜ then r+s else 0 := by
      by_cases hi : i ∈ E <;> simp [hi]
    simp only [hv,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,smul_eq_mul]
  rw [width_sum]
  simp only [he,Finset.sum_add_distrib,hc,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    Fintype.card_fin,← Finset.compl_eq_univ_sdiff]
  zify [hd,ha] at ht hD hE ⊢
  nlinarith

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (D : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ) (p : Matching w)
  (hn : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p ≠ 0)

include hn

/-- If the Wick factor of a matching is not zero, the number of all odd letters has the parity of
the sum of the degrees of the propagators plus the number of the odd letters which remain. -/
theorem free_pow :
    let o := Sum.elim G.odd A.odd
    (-1 : ℂ)^(oddPlaces o a).card =
      (-1 : ℂ)^(∑ i, edgeDegree (colors D w a p) h t r s i) *
        (-1 : ℂ)^(oddPlaces o (a ∘ freeLabel p)).card := by
  let E : Finset (Fin p.val.card) := Finset.univ
  let S := oddPlaces (Sum.elim G.odd A.odd) a
  have ht (i : Fin l) : rankOf p i ∉ Koszul.marked E ↔ i ∈ unused p := by
    rw [← Within.rank_last]
    generalize rankOf p i = j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [E,(Fin.castSucc_lt_last _).ne]
  have hu : S.filter (fun i => rankOf p i ∉ Koszul.marked E) = (freeOdd p S).map
      (freeLabel p).toEmbedding := by
    rw [Within.freeOdd_map]
    ext i
    simp only [Finset.mem_filter,ht,Finset.mem_inter]
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun i => rankOf p i ∈ Koszul.marked E)
  rw [hu,Finset.card_map] at hc
  have hf : freeOdd p S = oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p) := by
    ext i
    simp [freeOdd,S,oddPlaces]
  dsimp only
  rw [← hc,pow_add,hf,fibres_pow,Koszul.marked,Finset.prod_map,← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : S.filter (fun j => rankOf p j = i.castSucc) = S ∩ ends (label p i) := by
    ext j
    rw [Finset.mem_filter,rank_fibre,Finset.mem_inter]
  rw [count,Fin.coe_castSuccEmb,he]
  exact edge_parity G A D w a p hn i

/-- **The remaining letters of a graph with `τ = 0`** and a vertex on the defect have, together with
the coefficients of all words, the parity `h+t+1`. The coefficient at the vertex `i` has the parity
`u i`, and a word and its coefficient have together the parity of the dimension of their vertex. The
Wick factor of the matching is not zero. -/
theorem output_parity (hd : 0 < h+t) (hm : D.Nonempty)
    (ht : Graph.Defect.Intrinsic.tau D (graph p) (colors D w a p) Finset.univ h t r s = 0)
    (u : Fin (n+1) → ℕ)
    (hp : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (width D h t r s)) :
    (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)).card + ∑ i, u i) =
      (-1 : ℂ)^(h+t+1) := by
  have hh := profile_sum _ _ _ Finset.univ hp
  rw [pow_add,← field_pow,degree_count D _ _ hd hm ht,pow_add] at hh
  simp only [Finset.mem_univ,Finset.filter_true] at hh
  rw [free_pow G A D a p hn,mul_assoc,← pow_add] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hh

end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.IntrinsicEta
public import HTProof.Fields.DefectDegree

/-!
# Two-colour degree balance

Section 7, F1 and F2. Each propagator removes a pair of letters
of its own contraction parity. Mixed tightness makes the remaining
degree the defect volume degree plus one.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open scoped Classical
open Graph Koszul Operator JetWord
variable {ι κ : Type} {n m h t r s l : ℕ}

def edgeDegree (E : Finset (Fin m)) (h t r s : ℕ) (i : Fin m) :=
  (if i ∈ E then h+t else h+r+(t+s))-1

theorem degree_count (D : Finset (Fin n)) (B : Graph n m) (E : Finset (Fin m))
    (hd : 0 < h+t) (hm : D.Nonempty)
    (ht : Graph.Defect.Intrinsic.tau D B E Finset.univ h t r s = 0) :
    ∑ i, profile D h t r s i = (∑ i, edgeDegree E h t r s i) + (h+t+1) := by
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
  rw [profile_card]
  simp only [he,Finset.sum_add_distrib,hc,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    Fintype.card_fin,← Finset.compl_eq_univ_sdiff]
  zify [hd,ha] at ht hD hE ⊢
  nlinarith

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t)
  (D : Finset (Fin (n+1))) {w : Fin l → Fin (n+1)} (a : Fin l → ι ⊕ κ) (p : Matching w)
  (hn : wickFactor (oddPlaces (Sum.elim G.odd A.odd) a) (pair G A D w a) p ≠ 0)

include hn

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

theorem output_parity (hd : 0 < h+t) (hm : D.Nonempty)
    (ht : Graph.Defect.Intrinsic.tau D (graph p) (colors D w a p) Finset.univ h t r s = 0)
    (u : Fin (n+1) → ℕ)
    (hp : Profile (count (oddPlaces (Sum.elim G.odd A.odd) a) w) u (profile D h t r s)) :
    (-1 : ℂ)^((oddPlaces (Sum.elim G.odd A.odd) (a ∘ freeLabel p)).card + ∑ i, u i) =
      (-1 : ℂ)^(h+t+1) := by
  have hh := profile_sum _ _ _ Finset.univ hp
  rw [pow_add,← field_pow,degree_count D _ _ hd hm ht,pow_add] at hh
  simp only [Finset.mem_univ,Finset.filter_true] at hh
  rw [free_pow G A D a p hn,mul_assoc,← pow_add] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hh

end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.BracketOutput
public import HTProof.Fields.MixedParity

/-!
# Parity of a nonzero output word

Layers F and D, statements F1 and D1. Count the actual free odd
letters of the first matching. With the parameters included their
total parity is d+1, so multiplication by θ gives an allowed input
of the second bracket.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct
open scoped Classical

variable {n k m l H T : ℕ} {w : Fin l → Fin (n+1)}

theorem laman_degree (F : Graph n m) (hd : 0 < H+T) (hL : F.Laman H T) :
    (H+T)*n = (H+T-1)*m + (H+T+1) := by
  have he : F.edgeSet Finset.univ = Finset.univ := by
    ext i
    rw [F.mem_edgeSet]
    simp
  have h := hL.1
  rw [tau,← edgeSet_card,he] at h
  simp only [Finset.card_univ,Fintype.card_fin] at h
  zify [hd]
  push_cast at h
  linarith

theorem laman_even (F : Graph n m) (hd : 0 < H+T) (hL : F.Laman H T) :
    (-1 : ℂ)^((H+T)*n) = 1 := by
  rw [← square_sign,mul_assoc,laman_degree F hd hL,mul_add,← mul_assoc,pow_add,
    ((Nat.even_mul_pred_self (H+T)).mul_right _).neg_one_pow,
    (Nat.even_mul_succ_self _).neg_one_pow,one_mul]

/-- On a Laman graph the sign of the diagonal face is `(-1)^d`. -/
theorem diagonal_laman (F : Graph (n+1) m) (hd : 0 < H+T) (hL : F.Laman H T) :
    diagonal (H+T) (n+1) = (-1 : ℂ)^(H+T) := by
  have h := laman_even F hd hL
  have hs : (-1 : ℂ)^(H+T) * (-1)^(H+T) = 1 := by rw [← mul_pow]; simp
  rw [mul_add,mul_one,pow_add] at h
  rw [diagonal,Nat.add_sub_cancel,← mul_assoc,square_sign]
  linear_combination ((-1 : ℂ)^(H+T)) * h - ((-1 : ℂ)^((H+T)*n)) * hs

theorem free_odd_pow (p : Matching w) (s : Finset (Fin l)) {d : ℕ}
    (he : EdgeParity s (rankOf p) d) :
    (-1 : ℂ)^s.card = (-1 : ℂ)^((d-1)*p.val.card) * (-1 : ℂ)^(freeOdd p s).card := by
  let E : Finset (Fin p.val.card) := Finset.univ
  have ht (i : Fin l) : rankOf p i ∉ marked E ↔ i ∈ unused p := by
    rw [← Within.rank_last]
    generalize rankOf p i = j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [E,(Fin.castSucc_lt_last _).ne]
  have hu : s.filter (fun i => rankOf p i ∉ marked E) = (freeOdd p s).map
      (freeLabel p).toEmbedding := by
    rw [Within.freeOdd_map]
    ext i
    simp only [Finset.mem_filter,ht,Finset.mem_inter]
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun i => rankOf p i ∈ marked E)
  rw [hu,Finset.card_map] at hc
  rw [← hc,pow_add,paired_pow E he,show E.card = p.val.card by simp [E]]

namespace Operator.PairingData

variable {ι : Type} (G : PairingData ι H T) (a : Fin l → ι)
  (t : Fin (n+1) → ℕ) {B : Finset (Fin (n+1))}
  {hB : B.card = k+1} (q : Matching (sectionOwner w hB))
  (P : Jets (Fin (sectionSet w B).card) H)

theorem output_support (p : Matching w) (U : Jets (Fin l) H)
    (hn : G.output a 1 p U ≠ 0) :
    (graph p).Laman H T ∧ EdgeParity (oddPlaces G.odd a) (rankOf p) (H+T) := by
  unfold output at hn
  split at hn
  · rename_i hL
    refine ⟨hL.2.1,rank_parity _ _ p (G.fields.pair_parity a) ?_⟩
    intro hz
    simp [wickFactor,hz] at hn
  · exact (hn rfl).elim

theorem selected_parity (hd : 0 < H+T)
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hn : G.output (a ∘ sectionLabel w B) 1 q P ≠ 0) :
    (-1 : ℂ)^((oddPlaces G.odd (a ∘ sectionLabel w B ∘ freeLabel q)).card + ∑ i ∈ B, t i) =
      (-1 : ℂ)^(H+T+1) := by
  obtain ⟨hL,he⟩ := G.output_support _ q P hn
  have hv := total_pow B hp
  rw [pow_add,← field_pow,section_odd,Finset.card_map,free_odd_pow _ _ he,hB,
    laman_degree _ hd hL,pow_add,mul_assoc] at hv
  have hf : oddPlaces G.odd (a ∘ sectionLabel w B ∘ freeLabel q) =
      freeOdd q (oddPlaces G.odd (a ∘ sectionLabel w B)) := G.fields.free_odd (a ∘ sectionLabel w B) q
  rw [hf,pow_add]
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hv

end Operator.PairingData
end HTProof.Pairing
end

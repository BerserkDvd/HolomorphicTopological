module

public import HTProof.Fields.KoszulSigns
public import HTProof.Fields.MarkedParity

/-!
# Field parity and parameter parity

Statements F1 and D1. A word and its coefficient have total
parity d. The field part of an inner output therefore has parity
d + 1 plus the parity of its coefficient. In moving the inner
pairs past exterior fields we must keep their Koszul sign.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open Graph
open scoped Classical

variable {l n m d : ℕ}

def TotalParity (f t : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ i, (-1 : ℂ)^(f i + t i) = (-1 : ℂ)^d

variable {f t : Fin n → ℕ} (B : Finset (Fin n))

theorem total_pow (hp : TotalParity f t d) :
    (-1 : ℂ)^((∑ i ∈ B, f i) + ∑ i ∈ B, t i) = (-1 : ℂ)^(d * B.card) := by
  rw [← Finset.sum_add_distrib,← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ => hp i

def vertexShuffle (f : Fin n → ℕ) (A : Finset (Fin n)) :=
  ∏ i, ∏ j, crossFactor A i j ^ (f i * f j)

theorem vertexShuffle_sq (f : Fin n → ℕ) :
    vertexShuffle f B * vertexShuffle f B = 1 := by
  rw [vertexShuffle,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← mul_pow]
  unfold crossFactor
  split <;> simp

theorem field_pow (s : Finset (Fin l)) (w : Fin l → Fin n) :
    (-1 : ℂ) ^ (s.filter fun i => w i ∈ B).card = (-1 : ℂ) ^ ∑ i ∈ B, count s w i := by
  rw [fibres_pow,Finset.prod_pow_eq_pow_sum]

variable {s : Finset (Fin l)} {w : Fin l → Fin n} {e : Fin l → Fin (m+1)}
  (E : Finset (Fin m))

theorem paired_pow (he : EdgeParity s e d) :
    (-1 : ℂ) ^ (s.filter fun i => e i ∈ marked E).card = (-1 : ℂ)^((d-1)*E.card) := by
  rw [fibres_pow,marked,Finset.prod_map]
  unfold EdgeParity at he
  simp only [Fin.coe_castSuccEmb,he,Finset.prod_const,pow_mul]

/-- The spectator sign is the same whether computed on the fields
or on the coefficients of the exterior words. -/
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

theorem inner_degree {H T : ℕ} (G : Graph n m) (hd : 0 < H+T)
    (hl : (G.induced B).Laman H T) :
    (H+T)*B.card = (H+T-1)*(G.edgeSet B).card + (H+T+1) := by
  have h := (G.tau_induced_univ B (H := H) (T := T)).symm.trans hl.1
  rw [tau,← edgeSet_card] at h
  zify [hd]
  push_cast at h
  linarith

theorem output_degree {H T : ℕ} (G : Graph n m) (hd : 0 < H+T)
    (hl : (G.induced B).Laman H T) (hp : TotalParity f t (H+T)) :
    (-1 : ℂ)^((∑ i ∈ B, f i) + (H+T+1 + ∑ i ∈ B, t i)) =
      (-1 : ℂ)^((H+T-1)*(G.edgeSet B).card) := by
  rw [add_comm (H+T+1),← add_assoc,pow_add,total_pow B hp,inner_degree B G hd hl,
    pow_add,mul_assoc,negOne_sq,mul_one]

end HTProof.Pairing.Koszul
end

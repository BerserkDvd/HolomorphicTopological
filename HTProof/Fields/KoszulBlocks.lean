module

public import HTProof.Fields.KoszulOrders

/-!
# Input, contraction, and spectator blocks

Layer F, statement F1. Odd symbols include odd parameters. The
vertex fibres have parity d. Each paired fibre has parity d − 1.
The last edge label denotes all surviving letters and its parity
is unrestricted.
-/

@[expose] public section

namespace HTProof.Pairing.Koszul

open Graph

variable {l n m : ℕ}

def Parity (s : Finset (Fin l)) (w : Fin l → Fin n) (d : ℕ) : Prop :=
  ∀ i, (-1 : ℂ) ^ count s w i = (-1 : ℂ) ^ d

def EdgeParity (s : Finset (Fin l)) (e : Fin l → Fin (m+1)) (d : ℕ) : Prop :=
  ∀ i : Fin m, (-1 : ℂ) ^ count s e i.castSucc = (-1 : ℂ) ^ (d - 1)

def marked (E : Finset (Fin m)) := E.map Fin.castSuccEmb

@[simp] theorem mem_marked (E : Finset (Fin m)) (i : Fin m) :
    i.castSucc ∈ marked E ↔ i ∈ E := by simp [marked]

@[simp] theorem last_not_marked (E : Finset (Fin m)) : Fin.last _ ∉ marked E := by
  simp [marked]

theorem parity_mul {x y a b : ℕ} (h : (-1 : ℂ)^x = (-1 : ℂ)^a)
    (k : (-1 : ℂ)^y = (-1 : ℂ)^b) :
    (-1 : ℂ)^(x*y) = (-1 : ℂ)^(a*b) := by
  rw [pow_mul, h, ← pow_mul, mul_comm a y, pow_mul, k, ← pow_mul, mul_comm b a]

theorem prod_cross (S : Finset (Fin n)) (d : ℕ) :
    (∏ i, ∏ j, crossFactor S i j ^ (d*d)) = shuffleSign d S Sᶜ := by
  have h (i) : (∏ j, crossFactor S i j ^ (d*d)) =
      if i ∈ S then ((-1 : ℂ)^(d*d)) ^ (Sᶜ.filter fun j => j < i).card else 1 := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ← Finset.prod_const, Finset.prod_filter,
        ← Finset.univ_inter Sᶜ, ← Finset.prod_ite_mem]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S <;> by_cases hji : j < i <;> simp [crossFactor,hi,hj,hji]
    · simp [crossFactor,hi]
  simp only [h, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum,
    shuffleSign, crossings]
  rw [pow_mul _ (d*d)]

theorem vertex_sign {s : Finset (Fin l)} {w : Fin l → Fin n} {d : ℕ} (hw : Parity s w d)
    (S : Finset (Fin n)) :
    signs s (grouped w) (front (fun i => w i ∈ S) (grouped w)) = shuffleSign d S Sᶜ := by
  rw [signs_front, ← prod_cross]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  unfold crossFactor
  split
  · exact parity_mul (hw i) (hw j)
  · simp

theorem edge_sign {s : Finset (Fin l)} {e : Fin l → Fin (m+1)} {d : ℕ}
    (he : EdgeParity s e d) (E : Finset (Fin m)) :
    signs s (grouped e) (front (fun i => e i ∈ marked E) (grouped e)) =
      shuffleSign (d-1) E Eᶜ := by
  rw [signs_front, ← prod_cross, Fin.prod_univ_castSucc]
  have ht (j) : crossFactor (marked E) (Fin.last m) j = 1 := by simp [crossFactor]
  simp only [ht, one_pow, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  have hb : crossFactor (marked E) i.castSucc (Fin.last m) = 1 := by simp [crossFactor, (Fin.castSucc_lt_last i).not_gt]
  rw [hb, one_pow, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [crossFactor, mem_marked, Fin.castSucc_lt_castSucc_iff]
  split
  · exact parity_mul (he i) (he j)
  · simp

theorem fibres_pow (s : Finset (Fin l)) (w : Fin l → Fin n)
    (S : Finset (Fin n)) :
    (-1 : ℂ)^(s.filter fun i => w i ∈ S).card = ∏ v ∈ S, (-1 : ℂ)^count s w v := by
  rw [← Finset.prod_const, ← Finset.prod_fiberwise_of_maps_to
    (g := w) (t := S) (fun _ h => (Finset.mem_filter.mp h).2)]
  refine Finset.prod_congr rfl fun v hv => ?_
  have h : (s.filter fun i => w i ∈ S).filter (fun i => w i = v) = s.filter (fun i => w i = v) := by
    ext i
    by_cases hi : w i = v <;> simp [hi,hv]
  rw [h, Finset.prod_const]
  rfl

theorem spectators {s : Finset (Fin l)} {w : Fin l → Fin n} {e : Fin l → Fin (m+1)}
    {d : ℕ} (hw : Parity s w d) (he : EdgeParity s e d)
    (B : Finset (Fin n)) (E : Finset (Fin m)) :
    (∏ i ∈ s, ∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) = 1 := by
  have hh (i) : (∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      if e i ∈ marked E then (-1 : ℂ)^(s.filter fun j => w j ∈ B).card else 1 := by
    by_cases h : e i ∈ marked E
    · simp only [h, true_and, ite_true, ← Finset.prod_filter, Finset.prod_const]
    · simp [h]
  unfold Parity at hw
  unfold EdgeParity at he
  simp only [hh, ← Finset.prod_filter, Finset.prod_const, fibres_pow, hw]
  rw [← pow_mul, ← pow_mul]
  have hp : (-1 : ℂ) ^ (s.filter fun i => e i ∈ marked E).card =
      (-1 : ℂ) ^ ((d-1)*E.card) := by
    rw [fibres_pow, marked, Finset.prod_map]
    simp only [Fin.coe_castSuccEmb, he, Finset.prod_const, pow_mul]
  rw [← mul_assoc, parity_mul (rfl : (-1 : ℂ) ^ (d*B.card) = _) hp,
    show d * B.card * ((d-1)*E.card) = d*(d-1)*(B.card*E.card) by ring]
  exact ((Nat.even_mul_pred_self d).mul_right _).neg_one_pow

end HTProof.Pairing.Koszul

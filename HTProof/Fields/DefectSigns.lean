module

public import HTProof.Fields.CoefficientOrder

/-!
# Graded shuffles for vertices of different integration degrees

Section 7, F1 and D3. Moving the inside vertices after the spectators
uses the actual integration degree of each vertex. Moving the contracted
letters still uses the bulk edge parity.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Koszul
open Graph
open scoped Classical

variable {n m l d : ℕ} {R : Type} [Ring R] [Algebra ℂ R]
  (f t p : Fin n → ℕ) (r : Fin n → R) (B : Finset (Fin n))

def Profile (f t p : Fin n → ℕ) := ∀ i, (-1 : ℂ)^(f i + t i) = (-1 : ℂ)^(p i)

theorem profile_sum (hp : Profile f t p) :
    (-1 : ℂ)^((∑ i ∈ B, f i) + ∑ i ∈ B, t i) = (-1 : ℂ)^(∑ i ∈ B, p i) := by
  rw [← Finset.sum_add_distrib,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => hp i

def variableCrossing (i j : Fin n) :=
  interchange (t i) (f j) *
    (if j < i then interchange (f i) (f j) * interchange (p i) (p j) else 1)

theorem variable_ordered :
    koszulPairs (variableCrossing f t p) (indices B) =
      koszulPairs (fun i j => interchange (t i) (f j)) (indices B) := by
  rw [indices,pairs_ofFn,pairs_ofFn]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp [variableCrossing,h,((B.orderEmbOfFin rfl).strictMono h).not_gt]
  · simp [h]

theorem variable_swap (hp : Profile f t p) (hr : SuperCommutes t r) (i j : Fin n) :
    variableCrossing f t p i j • (r i * r j) = variableCrossing f t p j i • (r j * r i) := by
  have hh (a b : Fin n) (h : a < b) :
      variableCrossing f t p a b • (r a * r b) = variableCrossing f t p b a • (r b * r a) := by
    have he : interchange (f b + t b) (f a + t a) = interchange (p b) (p a) :=
      parity_mul (hp b) (hp a)
    rw [variableCrossing,variableCrossing,ite_eq_right h.not_gt,ite_eq_left h,mul_one,hr,
      smul_smul,← he]
    congr 1
    unfold interchange
    rw [mul_comm (f b + t b),add_mul,mul_add,mul_add,pow_add,pow_add,pow_add,
      mul_comm (t b),mul_comm (f b)]
    linear_combination -(-1 : ℂ)^(t a * f b) * (-1 : ℂ)^(t a * t b) *
      ((-1 : ℂ)^(f a*t b))^2 * (negOne_sq (f a*f b)) -
      (-1 : ℂ)^(t a * f b) * (-1 : ℂ)^(t a * t b) * (negOne_sq (f a*t b))
  rcases lt_trichotomy i j with h|h|h
  · exact hh i j h
  · rw [h]
  · exact (hh j i h).symm

theorem variable_product :
    ∏ i ∈ Bᶜ, ∏ j ∈ B, variableCrossing f t p i j =
      interchange (∑ i ∈ Bᶜ, t i) (∑ j ∈ B, f j) *
        vertexShuffle f Bᶜ * vertexShuffle p Bᶜ := by
  have h : (∏ i ∈ Bᶜ, ∏ j ∈ B, if j < i then interchange (f i) (f j) *
      interchange (p i) (p j) else 1) = vertexShuffle f Bᶜ * vertexShuffle p Bᶜ := by
    rw [vertexShuffle,vertexShuffle,← Finset.prod_mul_distrib]
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ _)
    · intro i hi
      simp at hi
      simp [crossFactor,hi]
    intro i hi
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ _)
    · intro j hj
      simp at hj
      simp [crossFactor,hj]
    intro j hj
    by_cases hji : j < i <;> simp [interchange,crossFactor,hi,hj,hji]
  simp only [variableCrossing,Finset.prod_mul_distrib]
  rw [h,mul_assoc]
  simp only [interchange,Finset.prod_pow_eq_pow_sum,Finset.sum_mul_sum]

theorem collect_profile (hp : Profile f t p) (hr : SuperCommutes t r) :
    collect f t r Finset.univ =
      (interchange (∑ i ∈ Bᶜ, t i) (∑ j ∈ B, f j) *
        vertexShuffle f Bᶜ * vertexShuffle p Bᶜ) • (collect f t r Bᶜ * collect f t r B) := by
  have hx := perm_pairs r (variableCrossing f t p) (variable_swap f t p r hp hr) (indices_split B)
  rw [pairs_append,variable_product,variable_ordered,variable_ordered,variable_ordered,
    List.map_append,List.prod_append] at hx
  unfold collect
  rw [← hx,smul_mul_assoc,mul_smul_comm]
  simp only [mul_smul]

variable {s : Finset (Fin l)} {w : Fin l → Fin n} {e : Fin l → Fin (m+1)} (E : Finset (Fin m))

theorem spectator_cross (he : EdgeParity s e d) :
    (∏ i ∈ s, ∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      interchange (∑ i ∈ B, count s w i) ((d-1)*E.card) := by
  have hh (i) : (∏ j ∈ s, if e i ∈ marked E ∧ w j ∈ B then (-1 : ℂ) else 1) =
      if e i ∈ marked E then (-1 : ℂ)^(s.filter fun j => w j ∈ B).card else 1 := by
    by_cases h : e i ∈ marked E
    · simp only [h,true_and,ite_true,← Finset.prod_filter,Finset.prod_const]
    · simp [h]
  simp only [hh,← Finset.prod_filter,Finset.prod_const]
  rw [← pow_mul,parity_mul (field_pow B s w) (paired_pow E he)]
  rfl

theorem wick_cross (he : EdgeParity s e d) (h : ∀ i, e i ∈ marked E → w i ∈ B) :
    nestedSigns s w e B E * interchange (∑ i ∈ Bᶜ, count s w i) ((d-1)*E.card) =
      vertexShuffle (count s w) Bᶜ * signs s (grouped w) (grouped e) *
        shuffleSign (d-1) E Eᶜ := by
  have ht := split s (fun i => w i ∈ B) (fun i => e i ∈ marked E) h (grouped w) (grouped e)
  have hs := spectator_cross (w := w) Bᶜ E he
  simp only [Finset.mem_compl] at hs
  rw [hs] at ht
  have hv := signs_front s w Bᶜ
  simp only [Finset.mem_compl] at hv
  rw [nestedSigns,← ht,vertexShuffle,← hv,← edge_sign he E,
    signs_symm s (grouped w) (front _ _),signs_trans,signs_trans]

end HTProof.Pairing.Koszul
end

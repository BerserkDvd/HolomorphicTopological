module

public import HTProof.Fields.MixedParity
public import HTProof.Fields.GradedProduct

/-!
# Moving coupling coefficients to the right

Layers F and D, statements F1 and D1. A homogeneous input is
written as a field word followed by a coefficient. When collecting
the coefficients on the right, each crosses the later field words.
The coefficient algebra need not be commutative.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Koszul

open Graph
open scoped Classical

variable {n d : ℕ} {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

def SuperCommutes (t : Fin n → ℕ) (r : Fin n → R) : Prop :=
  ∀ i j, r i * r j = interchange (t i) (t j) • (r j * r i)

def indices (B : Finset (Fin n)) := List.ofFn (B.orderEmbOfFin rfl)

theorem mem_indices (B : Finset (Fin n)) (i : Fin n) : i ∈ indices B ↔ i ∈ B := by
  rw [indices,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact B.orderEmbOfFin_mem rfl _
  · intro h
    obtain ⟨j,hj⟩ := (B.orderIsoOfFin rfl).surjective ⟨i,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem indices_nodup (B : Finset (Fin n)) : (indices B).Nodup :=
  List.nodup_ofFn.mpr (B.orderEmbOfFin rfl).injective

theorem indices_split (B : Finset (Fin n)) :
    (indices Bᶜ ++ indices B).Perm (indices Finset.univ) := by
  have hd : (indices Bᶜ).Disjoint (indices B) := by
    intro i hi hj
    exact (Finset.mem_compl.mp ((mem_indices _ _).mp hi)) ((mem_indices _ _).mp hj)
  rw [List.perm_ext_iff_of_nodup ((indices_nodup _).append (indices_nodup _) hd)
    (indices_nodup _)]
  intro i
  simp [mem_indices,or_comm,Classical.em]

theorem indices_prod (B : Finset (Fin n)) (u : Fin n → ℂ) :
    ((indices B).map u).prod = ∏ i ∈ B, u i := by
  rw [indices,List.map_ofFn,List.prod_ofFn,← Finset.prod_coe_sort B]
  exact Fintype.prod_equiv (B.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl

theorem pairs_append (b : Fin n → Fin n → ℂ) (A B : Finset (Fin n)) :
    koszulPairs b (indices A ++ indices B) =
      (∏ i ∈ A, ∏ j ∈ B, b i j) * (koszulPairs b (indices A) * koszulPairs b (indices B)) := by
  rw [← indices_prod]
  generalize indices A = l
  induction l with
  | nil => simp [koszulPairs]
  | cons i l ih =>
    rw [List.cons_append,koszulPairs,List.map_append,List.prod_append,ih,koszulPairs,
      List.map_cons,List.prod_cons,indices_prod]
    ring

variable (f t : Fin n → ℕ) (r : Fin n → R) (B : Finset (Fin n))

def collect : R :=
  koszulPairs (fun i j => interchange (t i) (f j)) (indices B) • ((indices B).map r).prod

theorem collect_map (φ : R →ₐ[ℂ] S) :
    φ (collect f t r B) = collect f t (φ ∘ r) B := by
  rw [collect,collect,map_smul,map_list_prod,List.map_map]

def crossing (d : ℕ) (i j : Fin n) :=
  interchange (t i) (f j) *
    (if j < i then interchange (f i) (f j) * interchange d d else 1)

theorem crossing_ordered :
    koszulPairs (crossing f t d) (indices B) =
      koszulPairs (fun i j => interchange (t i) (f j)) (indices B) := by
  rw [indices,pairs_ofFn,pairs_ofFn]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp [crossing,h,((B.orderEmbOfFin rfl).strictMono h).not_gt]
  · simp [h]

theorem crossing_swap (hp : TotalParity f t d) (hr : SuperCommutes t r) (i j : Fin n) :
    crossing f t d i j • (r i * r j) = crossing f t d j i • (r j * r i) := by
  have ht (a b : Fin n) (h : a < b) :
      crossing f t d a b • (r a * r b) = crossing f t d b a • (r b * r a) := by
    have he : interchange (f a + t a) (f b + t b) = interchange d d :=
      parity_mul (hp a) (hp b)
    rw [crossing,crossing,ite_eq_right h.not_gt,ite_eq_left h,mul_one,hr,
      smul_smul,← he]
    congr 1
    unfold interchange
    rw [add_mul,mul_add,mul_add,pow_add,pow_add,pow_add,mul_comm (t b),mul_comm (f b)]
    linear_combination -(-1 : ℂ)^(t a * f b) * (-1 : ℂ)^(t a * t b) *
      ((-1 : ℂ)^(f a*t b))^2 * (negOne_sq (f a*f b)) -
      (-1 : ℂ)^(t a * f b) * (-1 : ℂ)^(t a * t b) * (negOne_sq (f a*t b))
  rcases lt_trichotomy i j with h|h|h
  · exact ht i j h
  · rw [h]
  · exact (ht j i h).symm

theorem crossing_product (d : ℕ) :
    ∏ i ∈ Bᶜ, ∏ j ∈ B, crossing f t d i j =
      interchange (∑ i ∈ Bᶜ, t i) (∑ j ∈ B, f j) *
        vertexShuffle f Bᶜ * shuffleSign d Bᶜ B := by
  have h : (∏ i ∈ Bᶜ, ∏ j ∈ B, if j < i then interchange (f i) (f j) *
      interchange d d else 1) = vertexShuffle f Bᶜ * shuffleSign d Bᶜ B := by
    have hg := prod_cross Bᶜ d
    rw [compl_compl] at hg
    rw [vertexShuffle,← hg,← Finset.prod_mul_distrib]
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
  simp only [crossing,Finset.prod_mul_distrib]
  rw [h,mul_assoc]
  simp only [interchange,Finset.prod_pow_eq_pow_sum,Finset.sum_mul_sum]

theorem collect_split (hp : TotalParity f t d) (hr : SuperCommutes t r) :
    collect f t r Finset.univ =
      (interchange (∑ i ∈ Bᶜ, t i) (∑ j ∈ B, f j) *
        vertexShuffle f Bᶜ * shuffleSign d Bᶜ B) • (collect f t r Bᶜ * collect f t r B) := by
  have hx := perm_pairs r (crossing f t d) (crossing_swap f t r hp hr) (indices_split B)
  rw [pairs_append,crossing_product,crossing_ordered,crossing_ordered,crossing_ordered,
    List.map_append,List.prod_append] at hx
  unfold collect
  rw [← hx,smul_mul_assoc,mul_smul_comm]
  simp only [mul_smul]

end HTProof.Pairing.Koszul
end

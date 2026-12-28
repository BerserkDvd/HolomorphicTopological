module

public import HTProof.Universal.GraphSplitBerezin
public import HTProof.Universal.DefectFactors
public import HTProof.Universal.DefectRank

/-!
# Berezin coefficients for two blocks sharing the times

Section 7, U8. Expand in the two graph bases. In a nonzero term all position
generators of both graphs occur and the two sets of time generators are
disjoint. Recover the full sign from the monomials in the actual target.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical

variable {n p m h t r s : ℕ} {α : Type} [LinearOrder α] [Fintype α]

def clocks (M : Finset (GraphDir n m h t)) : Finset (Fin m) :=
  Finset.univ.filter fun e => time e ∈ M

theorem clock_mem (M : Finset (GraphDir n m h t)) (e : Fin m) :
    e ∈ clocks M ↔ time e ∈ M := by simp [clocks]

def basisWeight (M : Finset (GraphDir n m h t)) : ℂ :=
  ((coeff (clocks M) ∘ₗ fibreMap n m h t) (monomial M))⁻¹

theorem complete_coeff (M : Finset (GraphDir n m h t))
    (hm : ∀ v i, pos v i ∈ M) (x : Grassmann (GraphDir n m h t)) :
    coeff M x = basisWeight M * (coeff (clocks M) ∘ₗ fibreMap n m h t) x := by
  have he : fibreSet (n := n) (H := h) (T := t) (clocks M) = M := by
    ext j
    rcases GraphDir.cases j with ⟨v,i,rfl⟩ | ⟨e,rfl⟩
    · exact iff_of_true (pos_mem_fibreSet _ _ _) (hm v i)
    · rw [time_mem_fibreSet,clock_mem]
  have hL := eq_mul_coeff_of_scale (coeff (clocks M) ∘ₗ fibreMap n m h t)
    (fibreSet (clocks M)) (fun κ _ => coeff_fibreMap_scale (clocks M) κ)
  rw [he] at hL
  have hz := hL (refElt n h t (clocks M))
  rw [coeff_fibreMap_refElt] at hz
  have hn := left_ne_zero_of_mul (hz ▸ (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos Real.pi_pos (-((h*n : ℕ) : ℝ))).ne') :
    (coeff (clocks M) ∘ₗ fibreMap n m h t) (monomial M) *
      coeff M (refElt n h t (clocks M)) ≠ 0)
  rw [basisWeight,hL x,inv_mul_cancel_left₀ hn]

variable {a : GraphDir n m h t → α} {b : GraphDir p m r s → α}
  (ha : Function.Injective a) (hb : Function.Injective b)
  (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p m r s))

variable {S : Finset α}

def orientation (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p m r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p m r s)) : ℂ :=
  coeff S (Grassmann.ext a (monomial M) * Grassmann.ext b (monomial N))

include ha hb in
theorem multiplicity (hne : orientation S a b M N ≠ 0) (j : α) :
    (if j ∈ M.image a then (2 : ℂ) else 1) * (if j ∈ N.image b then (2 : ℂ) else 1) =
      if j ∈ S then 2 else 1 := by
  let κ := fun i => if i = j then (2 : ℂ) else 1
  have hx := coeff_scale κ S (Grassmann.ext a (monomial M) * Grassmann.ext b (monomial N))
  rw [map_mul,scale_ext ha,scale_ext hb,scale_monomial,scale_monomial,map_smul,map_smul,
    smul_mul_smul_comm,map_smul,smul_eq_mul] at hx
  simp only [Function.comp_apply] at hx
  rw [← Finset.prod_image ha.injOn (f := κ),
    ← Finset.prod_image hb.injOn (f := κ)] at hx
  simp only [κ,Finset.prod_ite_eq'] at hx
  exact mul_right_cancel₀ hne hx

variable (hS : ∀ v i, a (pos v i) ∈ S) (hT : ∀ v i, b (pos v i) ∈ S)
  (hpos : ∀ v i j, a (pos v i) ≠ b j)
  (hneg : ∀ v i j, b (pos v i) ≠ a j) (htime : ∀ e, a (time e) = b (time e))

include ha hb hpos hneg htime hS hT in
theorem admissible (hne : orientation S a b M N ≠ 0) :
    (∀ v i, pos v i ∈ M) ∧ (∀ v i, pos v i ∈ N) ∧ Disjoint (clocks M) (clocks N) := by
  have H := multiplicity ha hb M N hne
  refine ⟨fun v i => ?_,fun v i => ?_,Finset.disjoint_left.mpr fun e he hf => ?_⟩
  · have hx := H (a (pos v i))
    have hn : a (pos v i) ∉ N.image b :=
      fun h => let ⟨j,_,hj⟩ := Finset.mem_image.mp h; hpos v i j hj.symm
    by_contra h
    have hm : a (pos v i) ∉ M.image a := fun h' =>
      let ⟨j,hj,he⟩ := Finset.mem_image.mp h'; h (ha he ▸ hj)
    norm_num [hm,hn,hS] at hx
  · have hx := H (b (pos v i))
    have hm : b (pos v i) ∉ M.image a :=
      fun h => let ⟨j,_,hj⟩ := Finset.mem_image.mp h; hneg v i j hj.symm
    by_contra h
    have hn : b (pos v i) ∉ N.image b := fun h' =>
      let ⟨j,hj,he⟩ := Finset.mem_image.mp h'; h (hb he ▸ hj)
    norm_num [hm,hn,hT] at hx
  · have hx := H (a (time e))
    have hm := Finset.mem_image_of_mem a ((clock_mem M e).mp he)
    have hn : a (time e) ∈ N.image b :=
      (htime e).symm ▸ Finset.mem_image_of_mem b ((clock_mem N e).mp hf)
    by_cases hs : a (time e) ∈ S <;> norm_num [hm,hn,hs] at hx

def factor (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p m r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p m r s)) : ℂ :=
  orientation S a b M N * (basisWeight M * basisWeight N)

include ha hb hpos hneg htime hS hT in
theorem expand (x : Grassmann (GraphDir n m h t)) (y : Grassmann (GraphDir p m r s)) :
    coeff S (Grassmann.ext a x * Grassmann.ext b y) =
      ∑ M, ∑ N, factor S a b M N * ((coeff (clocks M) ∘ₗ fibreMap n m h t) x *
        (coeff (clocks N) ∘ₗ fibreMap p m r s) y) := by
  have hex {ι : Type} [LinearOrder ι] [Fintype ι] (z : Grassmann ι) :
      z = ∑ I, coeff I z • monomial I := (monomial.sum_repr z).symm
  conv_lhs => rw [hex x,hex y]
  simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  change (coeff M x * coeff N y) * orientation S a b M N = _
  by_cases hz : orientation S a b M N = 0
  · simp [factor,hz]
  obtain ⟨hx,hy,_⟩ := admissible ha hb M N hS hT hpos hneg htime hz
  rw [complete_coeff M hx x,complete_coeff N hy y,factor]
  ring

end HTProof.Graph.Defect
end

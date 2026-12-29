module

public import HTProof.Universal.GraphSplitBerezin

/-!
# The coefficients of a product of two forms with the same times

Layer U, for statement U8 of `SPEC.md` with a defect (section 7). The form of a graph with vertices
on the defect is a product of two forms, one in the positions along the defect and one in the normal
positions (`DefectFactors.lean`). The differentials of their positions are different generators, and
the differentials `dt_e` of the times are the same.

Let `a` and `b` be the maps which send the generators of the two forms to those of the product. For
a monomial `S` which contains all differentials of positions, the coefficient of `S` in the product
is a sum over pairs of monomials `M`, `N` of the two factors (`expand`). Only those pairs contribute
for which both contain all differentials of positions, and no `dt_e` occurs in both (`admissible`).
Therefore the terms are products of coefficients of the two forms after integration over the
differentials of their positions. The constant `factor` of such a pair is a sign times a power of
`π`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical

variable {n p m h t r s : ℕ} {α : Type} [LinearOrder α] [Fintype α]

/-- The edges `e` whose differential `dt_e` occurs in the monomial `M`. -/
def clocks (M : Finset (GraphDir n m h t)) : Finset (Fin m) :=
  Finset.univ.filter fun e => time e ∈ M

/-- An edge `e` belongs to `clocks M` if and only if `dt_e` occurs in `M`. -/
theorem clock_mem (M : Finset (GraphDir n m h t)) (e : Fin m) :
    e ∈ clocks M ↔ time e ∈ M := by simp [clocks]

/-- The inverse of the coefficient which the monomial `M` has after integration over the
differentials of the positions. It is a sign times a power of `π` if `M` contains all of these
differentials. -/
def basisWeight (M : Finset (GraphDir n m h t)) : ℂ :=
  ((coeff (clocks M) ∘ₗ fibreMap n m h t) (monomial M))⁻¹

/-- The coefficient of a monomial `M` which contains all differentials of positions, in terms of the
form after integration over these differentials. -/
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

/-- The coefficient of the monomial `S` in the product of the images of the monomials `M` and `N`.
For injective maps `a` and `b` it is zero or a sign. -/
def orientation (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p m r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p m r s)) : ℂ :=
  coeff S (Grassmann.ext a (monomial M) * Grassmann.ext b (monomial N))

include ha hb in
/-- If the coefficient `orientation` is not zero, then a generator occurs in `S` as often as in the
images of `M` and `N` together. -/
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
/-- Let `S` contain the differentials of all positions. If the coefficient `orientation` is not
zero, both monomials contain all differentials of the positions, and no `dt_e` occurs in both of
them. -/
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

/-- The constant of the pair `M`, `N` in `expand`: the coefficient `orientation` times the numbers
`basisWeight` of the two monomials. -/
def factor (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p m r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p m r s)) : ℂ :=
  orientation S a b M N * (basisWeight M * basisWeight N)

include ha hb hpos hneg htime hS hT in
/-- **The coefficient of a product of two forms with the same times** as a sum over pairs of
monomials of products of coefficients of the two forms, after integration over the differentials of
the positions. The monomial `S` contains the differentials of all positions. -/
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

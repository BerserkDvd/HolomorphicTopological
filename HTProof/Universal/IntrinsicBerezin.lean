module

public import HTProof.Universal.DefectBerezin

/-!
# A coefficient of the product of a tangential and a normal form

Layer U, for statement U8 of `SPEC.md` with a defect (section 7). The form of a graph with bulk
edges and defect edges is a product of two factors. The first one is a form in the tangential
positions of all vertices and in the times of all edges. The second one is a form in the normal
positions of the vertices in the bulk and in the times of the bulk edges only. The two are mapped by
`a` and `b` into one Grassmann algebra, in which the differentials of the times of the bulk edges
are common to both.

* `orientation`: the coefficient of the monomial `S` in the product of two monomials.
* `admissible`: let `S` contain all differentials of the positions. If the coefficient is not zero,
  each of the two monomials contains all differentials of its positions, and no differential of a
  time occurs in both.
* `expand`: so the coefficient of `S` in a product of two forms is a finite sum of products of
  coefficients of the two factors, each integrated over its positions in the sense of Berezin
  (`fibreMap`). The constants are `factor`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n p m l h t r s : ℕ} {α : Type} [LinearOrder α] [Fintype α]

variable {a : GraphDir n m h t → α} {b : GraphDir p l r s → α}
  (ha : Function.Injective a) (hb : Function.Injective b)
  (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p l r s))

variable {S : Finset α}

/-- The coefficient of the monomial `S` in the product of the images of the monomials `M` and
`N`. -/
def orientation (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p l r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p l r s)) : ℂ :=
  coeff S (Grassmann.ext a (monomial M) * Grassmann.ext b (monomial N))

include ha hb in
/-- If the coefficient `orientation` is not zero, a generator in `S` belongs to exactly one of the
two images, and the other generators belong to none. The statement compares the factors by which the
monomials change if one generator is multiplied by two. -/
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

variable {j : Fin l ↪ Fin m} (hS : ∀ v i, a (pos v i) ∈ S) (hT : ∀ v i, b (pos v i) ∈ S)
  (hpos : ∀ v i j, a (pos v i) ≠ b j)
  (hneg : ∀ v i j, b (pos v i) ≠ a j) (htime : ∀ e, a (time (j e)) = b (time e))

include ha hb hpos hneg htime hS hT in
/-- **The monomials which contribute**, that is, those for which `orientation` is not zero, contain
all differentials of the positions, and the sets of the times in the two monomials are disjoint,
after the inclusion `j` of the bulk edges into all edges. -/
theorem admissible (hne : orientation S a b M N ≠ 0) :
    (∀ v i, pos v i ∈ M) ∧ (∀ v i, pos v i ∈ N) ∧ Disjoint (Defect.clocks M) ((Defect.clocks N).map j) := by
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
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hf
    have hx := H (a (time (j k)))
    have hm := Finset.mem_image_of_mem a ((clock_mem M (j k)).mp he)
    have hn : a (time (j k)) ∈ N.image b :=
      (htime k).symm ▸ Finset.mem_image_of_mem b ((clock_mem N k).mp hk)
    by_cases hs : a (time (j k)) ∈ S <;> norm_num [hm,hn,hs] at hx

/-- The constant in the expansion `expand`: the coefficient `orientation` times the normalizations
of the two monomials in the integration over the differentials of the positions. -/
def factor (S : Finset α) (a : GraphDir n m h t → α) (b : GraphDir p l r s → α)
    (M : Finset (GraphDir n m h t)) (N : Finset (GraphDir p l r s)) : ℂ :=
  orientation S a b M N * (basisWeight M * basisWeight N)

include ha hb hpos hneg htime hS hT in
/-- **The expansion of a coefficient of the product** in products of coefficients of the two
factors, after the integration over the differentials of the positions. The set `S` contains all of
these differentials. -/
theorem expand (x : Grassmann (GraphDir n m h t)) (y : Grassmann (GraphDir p l r s)) :
    coeff S (Grassmann.ext a x * Grassmann.ext b y) =
      ∑ M, ∑ N, factor S a b M N * ((coeff (Defect.clocks M) ∘ₗ fibreMap n m h t) x *
        (coeff (Defect.clocks N) ∘ₗ fibreMap p l r s) y) := by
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

end HTProof.Graph.Defect.Intrinsic
end

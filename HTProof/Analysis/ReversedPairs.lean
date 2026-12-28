module

public import HTProof.Analysis.FormPullback

/-!
# Ordered products after an injective map of the indices

Layer A: no graph and no field appears here. Let `f` be an injective map between two ordered sets,
and let `s` be a finite set of elements. The sign `mapSign f s` is `(-1)^k` with the number `k` of
the pairs of elements of `s` whose order is reversed by `f`.

* **Unions** (`mapSign_union`): the sign of the union of two disjoint sets `s` and `t` is the
  product of the signs of `s` and of `t` and of the two signs `(-1)^κ`, before and after the map,
  where `κ` is the number of the pairs `c ∈ s`, `d ∈ t` with `d < c`.
* **Exchanges** (`mapSign_swap`): if `f` exchanges two elements of `s`, the sign is `-1`.
* **Odd generators.** If the generators are renamed by `f`, the monomial of `s` becomes the monomial
  of the image of `s`, times `mapSign f s` (`ext_monomial`). So the coefficients of a form change by
  these signs (`coeff_ext_injective`), and so does the ordered product of a family of one-forms
  (`prod_sort_map`).

For the proofs the signs are written as products over pairs. The statement about monomials is proved
by induction: one further element is added to `s`, which comes before all others, and its image is
moved to its place in the order, across the images which come before it.
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

open scoped Classical

variable {A B : Type} [LinearOrder A] [LinearOrder B]

/-- **The sign of the new order**: `(-1)^k` with the number `k` of the pairs of elements of `s`
whose order is reversed by the map `f`. -/
def mapSign (f : A → B) (s : Finset A) : ℂ :=
  (-1) ^ ((s ×ˢ s).filter fun i => i.1 < i.2 ∧ f i.2 < f i.1).card

/-- The sign of a number of elements as a product. -/
theorem neg_one_pow_card {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (-1 : ℂ) ^ (s.filter p).card = ∏ i ∈ s, if p i then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The sign of the new order as a product over all pairs. -/
theorem mapSign_eq_prod (f : A → B) (s : Finset A) :
    mapSign f s = ∏ i ∈ s, ∏ j ∈ s, if i < j ∧ f j < f i then -1 else 1 := by
  rw [mapSign, neg_one_pow_card, Finset.prod_product]

/-- The square of the sign. -/
theorem mapSign_mul_self (f : A → B) (s : Finset A) : mapSign f s * mapSign f s = 1 :=
  pow_mul_pow_eq_one _ (by norm_num)

/-- There is no sign if the map keeps the order of the elements of the set. -/
theorem mapSign_eq_one {f : A → B} {s : Finset A} (h : ∀ i ∈ s, ∀ j ∈ s, i < j → f i ≤ f j) :
    mapSign f s = 1 := by
  rw [mapSign_eq_prod]
  exact Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun j hj =>
    ite_eq_right fun h' => (h i hi j hj h'.1).not_gt h'.2

/-- **The sign of a union** of two disjoint sets `s` and `t` is the product of the signs of `s` and
of `t` and of the two signs `(-1)^κ`, before and after the map, where `κ` is the number of the pairs
`c ∈ s`, `d ∈ t` with `d < c`. -/
theorem mapSign_union [DecidableEq A] (f : A ↪ B) {s t : Finset A} (h : Disjoint s t) :
    mapSign f (s ∪ t) = mapSign f s * mapSign f t * ((-1) ^ (∑ c ∈ s, (t.filter (· < c)).card) *
      (-1) ^ (∑ c ∈ s.map f, ((t.map f).filter (· < c)).card)) := by
  -- the pairs of an element of `s` and an element of `t`
  have h1 : (∏ i ∈ s, ∏ j ∈ t, if i < j ∧ f j < f i then (-1 : ℂ) else 1) *
      (∏ i ∈ t, ∏ j ∈ s, if i < j ∧ f j < f i then (-1 : ℂ) else 1) =
        (∏ i ∈ s, ∏ j ∈ t, if j < i then (-1 : ℂ) else 1) *
          ∏ i ∈ s, ∏ j ∈ t, if f j < f i then (-1 : ℂ) else 1 := by
    rw [Finset.prod_comm (s := t)]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
      rcases lt_or_gt_of_ne (f.injective.ne hij) with h2 | h2 <;>
        simp [h1, h2, h1.not_gt, h2.not_gt]
  simp only [← Finset.prod_pow_eq_pow_sum, Finset.prod_map, neg_one_pow_card, mapSign_eq_prod,
    Finset.prod_union h, Finset.prod_mul_distrib, ← h1]
  ring

/-- The sign of a set with one further element. -/
theorem mapSign_insert [DecidableEq A] (f : A ↪ B) {s : Finset A} {a : A} (ha : a ∉ s) :
    mapSign f (insert a s) = mapSign f s *
      ((-1) ^ (s.filter (· < a)).card * (-1) ^ ((s.map f).filter (· < f a)).card) := by
  rw [Finset.insert_eq, mapSign_union f (Finset.disjoint_singleton_left.mpr ha),
    mapSign_eq_one (s := {a}) fun i hi j hj hij => ?_, one_mul, Finset.map_singleton,
    Finset.sum_singleton, Finset.sum_singleton]
  rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

/-! ### The exchange of two elements -/

section Swap

variable {s : Finset A} {x y : A}

/-- One of two different elements comes before the other one. -/
theorem sign_lt_mul_sign_lt (h : x ≠ y) :
    (if y < x then (-1 : ℂ) else 1) * (if x < y then -1 else 1) = -1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.not_gt]

variable [DecidableEq A]

/-- One further element in the number of the elements before `c`. -/
theorem neg_one_pow_insert (hx : x ∉ s) (c : A) : (-1 : ℂ) ^ ((insert x s).filter (· < c)).card =
    (if x < c then -1 else 1) * (-1) ^ (s.filter (· < c)).card := by
  rw [neg_one_pow_card, neg_one_pow_card, Finset.prod_insert hx]

/-- The exchange of two elements does not change the others: it maps a set of other elements to
itself, and it keeps their order. -/
theorem swap_of_notMem (hx : x ∉ s) (hy : y ∉ s) : s.map (Equiv.swap x y).toEmbedding = s ∧
    mapSign (Equiv.swap x y) s = 1 := by
  have h (i) (hi : i ∈ s) : Equiv.swap x y i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hi)) fun h => hy (h ▸ hi)
  refine ⟨?_, mapSign_eq_one fun i hi j hj hij => by rw [h i hi, h j hj]; exact hij.le⟩
  rw [Finset.map_eq_image]
  exact (Finset.image_congr h).trans Finset.image_id

/-- The sign of a set with one of the two elements which are exchanged: the product of the signs for
the numbers of the other elements before `x` and before `y`. -/
theorem mapSign_swap_insert (hx : x ∉ s) (hy : y ∉ s) : mapSign (Equiv.swap x y) (insert y s) =
    (-1) ^ (s.filter (· < y)).card * (-1) ^ (s.filter (· < x)).card := by
  have h := mapSign_insert (Equiv.swap x y).toEmbedding hy
  rwa [(swap_of_notMem hx hy).1, Equiv.coe_toEmbedding, (swap_of_notMem hx hy).2, one_mul,
    Equiv.swap_apply_right] at h

/-- **The exchange of two elements of a set** has the sign `-1`. -/
theorem mapSign_swap (h : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : mapSign (Equiv.swap x y) s = -1 := by
  let r := (s.erase x).erase y
  have hxr : x ∉ r := fun h' => Finset.notMem_erase x s (Finset.mem_of_mem_erase h')
  have hyr : y ∉ r := Finset.notMem_erase y _
  have hr : s = insert x (insert y r) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨h.symm, hy⟩), Finset.insert_erase hx]
  have h1 := mapSign_insert (Equiv.swap x y).toEmbedding (s := insert y r)
    fun h' => (Finset.mem_insert.mp h').elim h hxr
  rw [Finset.map_insert, (swap_of_notMem hxr hyr).1, Equiv.coe_toEmbedding,
    mapSign_swap_insert hxr hyr, Equiv.swap_apply_left, Equiv.swap_apply_right,
    neg_one_pow_insert hyr, neg_one_pow_insert hxr] at h1
  have h2 (n : ℕ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := pow_mul_pow_eq_one _ (by norm_num)
  have h3 {a b u v : ℂ} (ha : a * a = 1) (hb : b * b = 1) (h : u * v = -1) :
      b * a * (u * a * (v * b)) = -1 := by linear_combination a * a * (b * b) * h - a * a * hb - ha
  rw [hr, h1, h3 (h2 _) (h2 _) (sign_lt_mul_sign_lt h)]

end Swap

/-! ### Odd generators -/

variable [Fintype A] [Fintype B] (f : A ↪ B) (s : Finset A)

/-- **The monomial after a change of the names** of the generators. -/
theorem ext_monomial : ext f (monomial s) = mapSign f s • monomial (s.map f) := by
  induction s using Finset.induction_on_min with
  | empty => simp [mapSign, monomial_sorted]
  | insert a s h ih =>
    have ha : a ∉ s := fun h' => lt_irrefl a (h a h')
    have h1 := θ_mul_monomial (S' := insert a s) ha fun i => Finset.mem_insert
    have h2 : s.filter (· < a) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => (h i hi).not_gt
    rw [h2, Finset.card_empty, pow_zero, one_smul] at h1
    rw [← h1, map_mul, ih, ext_θ f.injective, mul_smul_comm,
      θ_mul_monomial (S' := (insert a s).map f) (by simpa using ha) (by simp [eq_comm]), smul_smul,
      mapSign_insert f ha, h2, Finset.card_empty, pow_zero, one_mul]

/-- **The coefficients after a change of the names** of the generators. -/
theorem coeff_ext_injective (y : Grassmann A) :
    coeff (s.map f) (ext f y) = mapSign f s * coeff s y := by
  have h : coeff (s.map f) ∘ₗ (ext f).toLinearMap = mapSign f s • coeff s :=
    monomial.ext fun I => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply, ext_monomial,
        map_smul, coeff, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, Finset.map_inj]
      split
      · next h => rw [h]
      · rw [mul_zero, mul_zero]
  exact DFunLike.congr_fun h y

/-- **The ordered product of one-forms after a change of the names** of the indices. -/
theorem prod_sort_map {J : Type*} (w : B → J → ℂ) :
    (((s.map f).sort (· ≤ ·)).map fun b => ExteriorAlgebra.ι ℂ (w b)).prod =
      mapSign f s • ((s.sort (· ≤ ·)).map fun a => ExteriorAlgebra.ι ℂ (w (f a))).prod := by
  -- the one-forms are the images of the generators under a linear map
  let U : (B → ℂ) →ₗ[ℂ] (J → ℂ) := (Pi.basisFun ℂ B).constr ℂ w
  have hU (b : B) : ExteriorAlgebra.map U (θ b) = ExteriorAlgebra.ι ℂ (w b) := by
    rw [θ, ExteriorAlgebra.map_apply_ι]
    refine congrArg _ (Eq.trans ?_ ((Pi.basisFun ℂ B).constr_basis ℂ w b))
    rw [Pi.basisFun_apply]
  have h1 := congrArg (ExteriorAlgebra.map U) (ext_monomial f s)
  rw [map_smul, monomial_sorted, monomial_sorted, map_list_prod, map_list_prod, map_list_prod,
    List.map_map, List.map_map, List.map_map] at h1
  have h2 : s.sort.map ((ExteriorAlgebra.map U ∘ ext f) ∘ (θ : A → Grassmann A)) =
      s.sort.map fun a => ExteriorAlgebra.ι ℂ (w (f a)) :=
    List.map_congr_left fun a _ => by
      rw [Function.comp_apply, Function.comp_apply, ext_θ f.injective, hU]
  have h3 : (s.map f).sort.map (ExteriorAlgebra.map U ∘ (θ : B → Grassmann B)) =
      (s.map f).sort.map fun b => ExteriorAlgebra.ι ℂ (w b) :=
    List.map_congr_left fun b _ => hU b
  rw [h2, h3] at h1
  rw [h1, smul_smul, mapSign_mul_self, one_smul]

end HTProof.Grassmann
end

module

public import HTProof.Analysis.CoeffHomogeneous
public import HTProof.Analysis.ListExpand
public import HTProof.Analysis.PermSign
public import HTProof.Analysis.Wedge

/-!
# Products of two sets of generators

Layer A of `SPEC.md`: no graph and no field appears here.

Let the indices `J` contain two disjoint families, the images of injections `f₁ : J₁ → J` and
`f₂ : J₂ → J`.

* `Grassmann.map_prod_ι`: a linear map of the one-forms acts on each factor of an ordered product.
* `Grassmann.ext`: the algebra map which extends the generators along an injection: it sends
  `θ j` to `θ (f j)`.
* `Grassmann.apply_ext_mul_ext`: a linear functional which is homogeneous under the scalings
  of the generators, applied to a product of an element in the first family of generators and
  an element in the second, factorizes: it is determined by its value on one pair of reference
  elements.
* `Grassmann.prod_map_ι_shuffle`: an ordered product of vectors, some marked, is the product of
  the marked ones times the product of the others, with the Koszul sign `(-1)^invCount`.
* `Grassmann.prod_map_ι_add_of_mem`: in an ordered product, vectors may be changed by elements
  of a subspace `W` if the product already contains as many vectors of `W` as its dimension.
* `Grassmann.berezin_prod_θ_mul`: Berezin integration of the product of the integrated
  generators times an element which does not contain them.
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J J₁ J₂ : Type*}

/-- Extension by zero of a vector along a map of the indices. -/
noncomputable def extLin (f : J₁ → J) : (J₁ → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun v := Function.extend f v 0
  map_add' v w := by simpa using Function.extend_add f v w 0 0
  map_smul' c v := by simpa using Function.extend_smul c f v 0

theorem extLin_apply {f : J₁ → J} (hf : Function.Injective f) (v : J₁ → ℂ) (j : J₁) :
    extLin f v (f j) = v j :=
  hf.extend_apply v 0 j

theorem extLin_apply_of_notMem (f : J₁ → J) (v : J₁ → ℂ) {j : J} (hj : ∀ i, f i ≠ j) :
    extLin f v j = 0 :=
  Function.extend_apply' v (0 : J → ℂ) j fun ⟨i, hi⟩ => hj i hi

theorem extLin_single [DecidableEq J₁] [DecidableEq J] {f : J₁ → J} (hf : Function.Injective f)
    (j : J₁) (c : ℂ) : extLin f (Pi.single j c) = Pi.single (f j) c := by
  funext k
  by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [extLin_apply hf]
    by_cases hij : i = j
    · rw [hij, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne fun h => hij (hf h)]
  · rw [extLin_apply_of_notMem f _ fun i hi => hk ⟨i, hi⟩]
    rw [Pi.single_eq_of_ne fun h => hk ⟨j, h.symm⟩]

/-- A pointwise product with an extended vector is the extension of the product with the
restricted factors. -/
theorem mul_extLin {f : J₁ → J} (hf : Function.Injective f) (κ : J → ℂ) (v : J₁ → ℂ) :
    κ * extLin f v = extLin f ((κ ∘ f) * v) := by
  funext k
  by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [Pi.mul_apply, extLin_apply hf, extLin_apply hf]
    rfl
  · rw [Pi.mul_apply, extLin_apply_of_notMem f _ fun i hi => hk ⟨i, hi⟩,
      extLin_apply_of_notMem f _ fun i hi => hk ⟨i, hi⟩, mul_zero]

/-- The product over a set of indices of factors which are one outside the image of an
injection. -/
theorem prod_extend_one {f : J₁ → J} (hf : Function.Injective f) (κ₁ : J₁ → ℂ) (M : Finset J)
    (M₁ : Finset J₁) (hM₁ : ∀ j, j ∈ M₁ ↔ f j ∈ M) :
    ∏ j ∈ M, Function.extend f κ₁ (1 : J → ℂ) j = ∏ j ∈ M₁, κ₁ j := by
  classical
  have hsub : M₁.map ⟨f, hf⟩ ⊆ M := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    exact (hM₁ j).mp hj
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun j _ => ?_
    exact hf.extend_apply κ₁ 1 j
  · intro k hkM hk
    refine Function.extend_apply' κ₁ (1 : J → ℂ) k fun ⟨i, hi⟩ => hk ?_
    subst hi
    exact Finset.mem_map.mpr ⟨i, (hM₁ i).mpr hkM, rfl⟩

/-- A pointwise product with a basis vector. -/
theorem mul_single [DecidableEq J] (κ : J → ℂ) (j : J) (c : ℂ) :
    κ * Pi.single j c = κ j • (Pi.single j c : J → ℂ) := by
  funext k
  by_cases hk : k = j
  · rw [hk, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  · rw [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_of_ne hk, mul_zero, smul_zero]

/-- A linear map of the one-forms acts on each factor of an ordered product of one-forms. -/
theorem map_prod_ι (L : (J₁ → ℂ) →ₗ[ℂ] (J → ℂ)) (l : List (J₁ → ℂ)) :
    ExteriorAlgebra.map L (l.map (ExteriorAlgebra.ι ℂ)).prod =
      ((l.map L).map (ExteriorAlgebra.ι ℂ)).prod := by
  simp only [map_list_prod, List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι]

/-- **Extension of the generators** along a map of the indices. -/
noncomputable def ext (f : J₁ → J) : Grassmann J₁ →ₐ[ℂ] Grassmann J :=
  ExteriorAlgebra.map (extLin f)

theorem ext_ι (f : J₁ → J) (v : J₁ → ℂ) :
    ext f (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (extLin f v) := by
  simp only [ext, ExteriorAlgebra.map_apply_ι]

/-- Extending the generators along two injective maps, one after the other. -/
theorem ext_comp_injective {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] {f : I → J} {g : J → K}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : Grassmann I) :
    ext g (ext f x) = ext (g ∘ f) x := by
  have h : (ext g).comp (ext f) = ext (g ∘ f) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ I).ext fun i => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply,
      ext_ι, extLin_single hf, extLin_single hg, extLin_single (hg.comp hf), Function.comp_apply]
  exact DFunLike.congr_fun h x

theorem ext_prod_map_ι (f : J₁ → J) {α : Type*} (l : List α) (w : α → (J₁ → ℂ)) :
    ext f ((l.map fun i => ExteriorAlgebra.ι ℂ (w i)).prod)
      = (l.map fun i => ExteriorAlgebra.ι ℂ (extLin f (w i))).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact ext_ι f (w i)

/-- A scaling of the generators after an extension is the extension after the scaling by the
restricted factors. -/
theorem scale_ext {f : J₁ → J} (hf : Function.Injective f) (κ : J → ℂ) (x : Grassmann J₁) :
    scale κ (ext f x) = ext f (scale (κ ∘ f) x) := by
  have h : (scale κ).comp (ext f) = (ext f).comp (scale (κ ∘ f)) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, ext_ι,
      scale_ι]
    congr 1
    funext k
    by_cases hk : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [Pi.mul_apply, extLin_apply hf, extLin_apply hf]
      rfl
    · rw [Pi.mul_apply, extLin_apply_of_notMem f _ fun i hi => hk ⟨i, hi⟩,
        extLin_apply_of_notMem f _ fun i hi => hk ⟨i, hi⟩, mul_zero]
  exact DFunLike.congr_fun h x

theorem scale_one (x : Grassmann J) : scale (1 : J → ℂ) x = x := by
  have h : scale (1 : J → ℂ) = AlgHom.id ℂ (Grassmann J) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, scale_ι, one_mul,
      AlgHom.id_apply]
  rw [h, AlgHom.id_apply]

section Factor

variable [LinearOrder J] [Fintype J] [LinearOrder J₁] [Fintype J₁] [LinearOrder J₂] [Fintype J₂]

omit [Fintype J] [LinearOrder J₁] [LinearOrder J₂] [Fintype J₂] in
/-- A functional which is homogeneous under the scalings, composed with the multiplication of
extended elements, is homogeneous in the first element. -/
theorem apply_ext_mul_ext_scale {f₁ : J₁ → J} {f₂ : J₂ → J} (h₁ : Function.Injective f₁)
    (h₂ : Function.Injective f₂) (hdis : ∀ i j, f₁ i ≠ f₂ j) (L : Grassmann J →ₗ[ℂ] ℂ)
    (M : Finset J)
    (hL : ∀ κ : J → ℂ, (∀ j, κ j ≠ 0) → ∀ a, L (scale κ a) = (∏ j ∈ M, κ j) * L a)
    (M₁ : Finset J₁) (hM₁ : ∀ j, j ∈ M₁ ↔ f₁ j ∈ M) (y : Grassmann J₂) (κ₁ : J₁ → ℂ)
    (hκ₁ : ∀ j, κ₁ j ≠ 0) (x : Grassmann J₁) :
    L (ext f₁ (scale κ₁ x) * ext f₂ y) = (∏ j ∈ M₁, κ₁ j) * L (ext f₁ x * ext f₂ y) := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : J → ℂ, κ = Function.extend f₁ κ₁ 1 := ⟨_, rfl⟩
  have hκ1 : κ ∘ f₁ = κ₁ := by
    funext j
    rw [hκ]
    exact h₁.extend_apply κ₁ 1 j
  have hκout : ∀ k, (∀ i, f₁ i ≠ k) → κ k = 1 := by
    intro k hk
    rw [hκ]
    exact Function.extend_apply' κ₁ (1 : J → ℂ) k fun ⟨i, hi⟩ => hk i hi
  have hκ2 : κ ∘ f₂ = 1 := funext fun j => hκout (f₂ j) fun i => hdis i j
  have hκ0 : ∀ k, κ k ≠ 0 := by
    intro k
    by_cases hk : ∃ i, f₁ i = k
    · obtain ⟨i, rfl⟩ := hk
      have h := congrFun hκ1 i
      rw [Function.comp_apply] at h
      rw [h]
      exact hκ₁ i
    · rw [hκout k fun i hi => hk ⟨i, hi⟩]
      exact one_ne_zero
  have hprod : ∏ j ∈ M, κ j = ∏ j ∈ M₁, κ₁ j := by
    have hsub : M₁.map ⟨f₁, h₁⟩ ⊆ M := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      exact (hM₁ j).mp hj
    rw [← Finset.prod_subset hsub, Finset.prod_map]
    · refine Finset.prod_congr rfl fun j _ => ?_
      exact congrFun hκ1 j
    · intro k hkM hk
      refine hκout k fun i hi => hk ?_
      subst hi
      exact Finset.mem_map.mpr ⟨i, (hM₁ i).mpr hkM, rfl⟩
  have h := hL κ hκ0 (ext f₁ x * ext f₂ y)
  rw [map_mul, scale_ext h₁, scale_ext h₂, hκ1, hκ2, scale_one, hprod] at h
  exact h

omit [Fintype J] in
/-- **Factorization of a homogeneous functional on a product.** Let `L`, `L₁`, `L₂` be linear
functionals on the algebras with generators `J`, `J₁`, `J₂` which are homogeneous under the
scalings, with weights the sets `M`, `M₁ = f₁⁻¹ M`, `M₂ = f₂⁻¹ M`. Then `L` of a product of
extended elements is determined by one pair of reference elements `z₁`, `z₂`. -/
theorem apply_ext_mul_ext {f₁ : J₁ → J} {f₂ : J₂ → J} (h₁ : Function.Injective f₁)
    (h₂ : Function.Injective f₂) (hdis : ∀ i j, f₁ i ≠ f₂ j) (L : Grassmann J →ₗ[ℂ] ℂ)
    (M : Finset J)
    (hL : ∀ κ : J → ℂ, (∀ j, κ j ≠ 0) → ∀ a, L (scale κ a) = (∏ j ∈ M, κ j) * L a)
    (L₁ : Grassmann J₁ →ₗ[ℂ] ℂ) (M₁ : Finset J₁)
    (hL₁ : ∀ κ : J₁ → ℂ, (∀ j, κ j ≠ 0) → ∀ a, L₁ (scale κ a) = (∏ j ∈ M₁, κ j) * L₁ a)
    (hM₁ : ∀ j, j ∈ M₁ ↔ f₁ j ∈ M)
    (L₂ : Grassmann J₂ →ₗ[ℂ] ℂ) (M₂ : Finset J₂)
    (hL₂ : ∀ κ : J₂ → ℂ, (∀ j, κ j ≠ 0) → ∀ a, L₂ (scale κ a) = (∏ j ∈ M₂, κ j) * L₂ a)
    (hM₂ : ∀ j, j ∈ M₂ ↔ f₂ j ∈ M)
    (x z₁ : Grassmann J₁) (y z₂ : Grassmann J₂) :
    L (ext f₁ x * ext f₂ y) * (L₁ z₁ * L₂ z₂)
      = L (ext f₁ z₁ * ext f₂ z₂) * (L₁ x * L₂ y) := by
  -- in the first element
  have hfirst : ∀ (y : Grassmann J₂) (x : Grassmann J₁), L (ext f₁ x * ext f₂ y)
      = L (ext f₁ (monomial M₁) * ext f₂ y) * coeff M₁ x := by
    intro y x
    obtain ⟨B, hB⟩ : ∃ B : Grassmann J₁ →ₗ[ℂ] ℂ, ∀ x, B x = L (ext f₁ x * ext f₂ y) :=
      ⟨L ∘ₗ (LinearMap.mulRight ℂ (ext f₂ y)) ∘ₗ (ext f₁).toLinearMap, fun _ => rfl⟩
    have h := eq_mul_coeff_of_scale B M₁ (fun κ hκ a => by
      rw [hB, hB]
      exact apply_ext_mul_ext_scale h₁ h₂ hdis L M hL M₁ hM₁ y κ hκ a) x
    rw [hB, hB] at h
    exact h
  -- in the second element
  have hsecond : ∀ (x : Grassmann J₁) (y : Grassmann J₂), L (ext f₁ x * ext f₂ y)
      = L (ext f₁ x * ext f₂ (monomial M₂)) * coeff M₂ y := by
    intro x y
    obtain ⟨B, hB⟩ : ∃ B : Grassmann J₂ →ₗ[ℂ] ℂ, ∀ y, B y = L (ext f₂ y * ext f₁ x) :=
      ⟨L ∘ₗ (LinearMap.mulRight ℂ (ext f₁ x)) ∘ₗ (ext f₂).toLinearMap, fun _ => rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B' : Grassmann J₂ →ₗ[ℂ] ℂ, ∀ y, B' y = L (ext f₁ x * ext f₂ y) :=
      ⟨L ∘ₗ (LinearMap.mulLeft ℂ (ext f₁ x)) ∘ₗ (ext f₂).toLinearMap, fun _ => rfl⟩
    have h := eq_mul_coeff_of_scale B' M₂ (fun κ hκ a => by
      classical
      rw [hB', hB']
      obtain ⟨κ', hκ'⟩ : ∃ κ' : J → ℂ, κ' = Function.extend f₂ κ 1 := ⟨_, rfl⟩
      have hκ1 : κ' ∘ f₂ = κ := by
        funext j
        rw [hκ']
        exact h₂.extend_apply κ 1 j
      have hκout : ∀ k, (∀ i, f₂ i ≠ k) → κ' k = 1 := by
        intro k hk
        rw [hκ']
        exact Function.extend_apply' κ (1 : J → ℂ) k fun ⟨i, hi⟩ => hk i hi
      have hκ2 : κ' ∘ f₁ = 1 := funext fun j => hκout (f₁ j) fun i hi => hdis j i hi.symm
      have hκ0 : ∀ k, κ' k ≠ 0 := by
        intro k
        by_cases hk : ∃ i, f₂ i = k
        · obtain ⟨i, rfl⟩ := hk
          have h := congrFun hκ1 i
          rw [Function.comp_apply] at h
          rw [h]
          exact hκ i
        · rw [hκout k fun i hi => hk ⟨i, hi⟩]
          exact one_ne_zero
      have hprod : ∏ j ∈ M, κ' j = ∏ j ∈ M₂, κ j := by
        have hsub : M₂.map ⟨f₂, h₂⟩ ⊆ M := by
          intro k hk
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
          exact (hM₂ j).mp hj
        rw [← Finset.prod_subset hsub, Finset.prod_map]
        · refine Finset.prod_congr rfl fun j _ => ?_
          exact congrFun hκ1 j
        · intro k hkM hk
          refine hκout k fun i hi => hk ?_
          subst hi
          exact Finset.mem_map.mpr ⟨i, (hM₂ i).mpr hkM, rfl⟩
      have h := hL κ' hκ0 (ext f₁ x * ext f₂ a)
      rw [map_mul, scale_ext h₁, scale_ext h₂, hκ1, hκ2, scale_one, hprod] at h
      exact h) y
    rw [hB', hB'] at h
    exact h
  have hx : L₁ x = L₁ (monomial M₁) * coeff M₁ x := eq_mul_coeff_of_scale L₁ M₁ hL₁ x
  have hz₁ : L₁ z₁ = L₁ (monomial M₁) * coeff M₁ z₁ := eq_mul_coeff_of_scale L₁ M₁ hL₁ z₁
  have hy : L₂ y = L₂ (monomial M₂) * coeff M₂ y := eq_mul_coeff_of_scale L₂ M₂ hL₂ y
  have hz₂ : L₂ z₂ = L₂ (monomial M₂) * coeff M₂ z₂ := eq_mul_coeff_of_scale L₂ M₂ hL₂ z₂
  rw [hfirst y x, hsecond (monomial M₁) y, hfirst z₂ z₁, hsecond (monomial M₁) z₂, hx, hz₁, hy,
    hz₂]
  ring

end Factor

/-- The number of pairs of an unmarked element followed, later in the list, by a marked
one. -/
def invCount {α : Type*} (p : α → Prop) [DecidablePred p] : List α → ℕ
  | [] => 0
  | i :: l => (if p i then 0 else (l.filter fun j => p j).length) + invCount p l

/-- **The Koszul sign of a shuffle.** An ordered product of vectors is the product of the
marked ones times the product of the others, with the sign of the number of pairs of an
unmarked vector followed by a marked one. -/
theorem prod_map_ι_shuffle {α : Type*} (p : α → Prop) [DecidablePred p] (w : α → (J → ℂ))
    (l : List α) :
    (l.map fun i => ExteriorAlgebra.ι ℂ (w i)).prod
      = (-1 : ℂ) ^ invCount p l
        • (((l.filter fun j => p j).map fun i => ExteriorAlgebra.ι ℂ (w i)).prod
          * ((l.filter fun j => ¬p j).map fun i => ExteriorAlgebra.ι ℂ (w i)).prod) := by
  induction l with
  | nil => simp [invCount]
  | cons i l ih =>
    by_cases hi : p i
    · simp only [List.map_cons, List.prod_cons, invCount, hi, ↓reduceIte, zero_add,
        List.filter_cons_of_pos, decide_true, not_true_eq_false, decide_false,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
      rw [ih, mul_smul_comm, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, invCount, hi, ↓reduceIte, decide_false,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, decide_true,
        List.filter_cons_of_pos]
      rw [ih, mul_smul_comm, ← mul_assoc]
      have hcomm := prod_mul_prod_comm [w i] ((l.filter fun j => p j).map w)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.length_cons, List.length_nil, zero_add, one_mul, List.map_map,
        List.length_map] at hcomm
      have hmap : ((l.filter fun j => p j).map fun i => ExteriorAlgebra.ι ℂ (w i))
          = (l.filter fun j => p j).map (ExteriorAlgebra.ι ℂ ∘ w) := rfl
      rw [hmap, hcomm, smul_mul_assoc, smul_smul, ← pow_add, mul_assoc, add_comm]

/-- **Changing vectors modulo a full subspace.** In an ordered product of vectors, the vectors
may be changed by elements of a subspace `W` if, among the vectors which are not changed, as
many as the dimension of `W` lie in `W`. -/
theorem prod_map_ι_add_of_mem [Finite J] {κ : Type*} [DecidableEq κ] (l : List κ)
    (hl : l.Nodup) (A B : κ → (J → ℂ)) (W : Submodule ℂ (J → ℂ)) (Q : Finset κ)
    (hQl : ∀ i ∈ Q, i ∈ l) (hQA : ∀ i ∈ Q, A i ∈ W) (hQB : ∀ i ∈ Q, B i = 0)
    (hB : ∀ i, B i ∈ W) (hdim : Module.finrank ℂ W ≤ Q.card) :
    (l.map fun i => ExteriorAlgebra.ι ℂ (A i + B i)).prod
      = (l.map fun i => ExteriorAlgebra.ι ℂ (A i)).prod := by
  have h1 : (l.map fun i => ExteriorAlgebra.ι ℂ (A i + B i))
      = l.map fun i => ExteriorAlgebra.ι ℂ (A i) + ExteriorAlgebra.ι ℂ (B i) := by
    simp only [map_add]
  rw [h1, prod_map_add_eq_sum l hl, Finset.sum_eq_single ∅]
  · simp
  · intro X hX hne
    have hXl : ∀ i ∈ X, i ∈ l := fun i hi => by
      have h := Finset.mem_powerset.mp hX hi
      simpa using h
    by_cases hXQ : ∃ i ∈ X, i ∈ Q
    · obtain ⟨i, hiX, hiQ⟩ := hXQ
      refine List.prod_eq_zero (List.mem_map.mpr ⟨i, hQl i hiQ, ?_⟩)
      simp only [hiX, ↓reduceIte, hQB i hiQ, map_zero]
    · have hXQ' : ∀ i ∈ X, i ∉ Q := fun i hi hq => hXQ ⟨i, hi, hq⟩
      obtain ⟨u, hu⟩ : ∃ u : κ → (J → ℂ), u = fun i => if i ∈ X then B i else A i := ⟨_, rfl⟩
      have hmap : (l.map fun i => if i ∈ X then ExteriorAlgebra.ι ℂ (B i)
            else ExteriorAlgebra.ι ℂ (A i))
          = (l.map u).map (ExteriorAlgebra.ι ℂ) := by
        rw [List.map_map, hu]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        split_ifs <;> rfl
      rw [hmap]
      refine prod_map_ι_eq_zero_of_sublist
        (l' := (l.filter fun i => i ∈ Q ∪ X).map u) (List.filter_sublist.map u) W ?_ ?_
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have hi' : i ∈ Q ∪ X := by simpa using (List.mem_filter.mp hi).2
        rw [hu]
        by_cases hiX : i ∈ X
        · simp only [hiX, ↓reduceIte]
          exact hB i
        · simp only [hiX, ↓reduceIte]
          exact hQA i ((Finset.mem_union.mp hi').resolve_right hiX)
      · rw [List.length_map, ← List.toFinset_card_of_nodup (hl.filter _)]
        have hset : (l.filter fun i => i ∈ Q ∪ X).toFinset = Q ∪ X := by
          ext i
          simp only [List.toFinset_filter, decide_eq_true_eq, Finset.mem_filter,
            List.mem_toFinset, and_iff_right_iff_imp]
          intro hi
          rcases Finset.mem_union.mp hi with h | h
          · exact hQl i h
          · exact hXl i h
        have hdisj : Disjoint Q X := Finset.disjoint_right.mpr hXQ'
        have hpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hset, Finset.card_union_of_disjoint hdisj]
        omega
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- An ordered product of vectors `A i + e i • B i`, under a linear functional, as a polynomial
in the scalars `e i`. -/
theorem apply_prod_map_ι_add_smul {κ : Type*} [DecidableEq κ] (L : Grassmann J →ₗ[ℂ] ℂ)
    (l : List κ) (hl : l.Nodup) (A B : κ → (J → ℂ)) (e : κ → ℂ) :
    L ((l.map fun i => ExteriorAlgebra.ι ℂ (A i + e i • B i)).prod)
      = ∑ X ∈ l.toFinset.powerset, (∏ i ∈ X, e i)
        * L ((l.map fun i => if i ∈ X then ExteriorAlgebra.ι ℂ (B i)
          else ExteriorAlgebra.ι ℂ (A i)).prod) := by
  have h1 : (l.map fun i => ExteriorAlgebra.ι ℂ (A i + e i • B i))
      = l.map fun i => ExteriorAlgebra.ι ℂ (A i) + e i • ExteriorAlgebra.ι ℂ (B i) := by
    simp only [map_add, map_smul]
  rw [h1, prod_map_add_eq_sum l hl, map_sum]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hXl : X ⊆ l.toFinset := Finset.mem_powerset.mp hX
  have h2 : (l.map fun i => if i ∈ X then e i • ExteriorAlgebra.ι ℂ (B i)
        else ExteriorAlgebra.ι ℂ (A i))
      = l.map fun i => (if i ∈ X then e i else 1)
        • (if i ∈ X then ExteriorAlgebra.ι ℂ (B i) else ExteriorAlgebra.ι ℂ (A i)) := by
    refine List.map_congr_left fun i _ => ?_
    split_ifs
    · rfl
    · rw [one_smul]
  rw [h2, prod_map_smul, map_smul, smul_eq_mul, ← List.prod_toFinset _ hl,
    Finset.prod_ite_mem, Finset.inter_eq_right.mpr hXl]

section Berezin

variable [LinearOrder J] [Fintype J]

omit [Fintype J] in
/-- Contraction with a generator kills the product of other generators times an element which
it kills. -/
theorem contract_prod_θ_mul_of_notMem (i : J) (l : List J) (h : i ∉ l) (ω : Grassmann J)
    (hω : contract i ω = 0) : contract i ((l.map θ).prod * ω) = 0 := by
  induction l with
  | nil => simpa using hω
  | cons j l ih =>
    have hij : i ≠ j := fun hij => h (hij ▸ List.mem_cons_self)
    have hl : i ∉ l := fun hl => h (List.mem_cons_of_mem _ hl)
    rw [List.map_cons, List.prod_cons, mul_assoc, contract_θ_mul, ih hl]
    simp only [hij, ↓reduceIte, zero_smul, mul_zero, sub_zero]

omit [Fintype J] in
/-- **Berezin integration of the integrated generators times a remainder.** If the remainder
is killed by the contractions with the generators of the list, the integral of the ordered
product of these generators times the remainder is the remainder. -/
theorem berezin_prod_θ_mul (l : List J) (hl : l.Nodup) (ω : Grassmann J)
    (hω : ∀ i ∈ l, contract i ω = 0) : berezin l ((l.map θ).prod * ω) = ω := by
  induction l with
  | nil => simp [berezin]
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.mp hl).1
    simp only [berezin, LinearMap.comp_apply, List.map_cons, List.prod_cons]
    rw [mul_assoc, contract_θ_mul,
      contract_prod_θ_mul_of_notMem j l hj ω (hω j List.mem_cons_self)]
    simp only [↓reduceIte, one_smul, mul_zero, sub_zero]
    exact ih (List.nodup_cons.mp hl).2 fun i hi => hω i (List.mem_cons_of_mem _ hi)

end Berezin

end Grassmann

end HTProof

module

public import HTProof.Analysis.CoeffHomogeneous
public import HTProof.Analysis.FormPullback

/-!
# Maps between the generators of Grassmann algebras

Layer A: no graph and no field appears here. For a map `f` of the indices of the generators, `ext f`
takes `θ i` to `θ (f i)`. For an injective map `f`, `relabel f` takes `θ (f i)` to `θ i`, and all
other generators to zero.

* `ext_ext`: the composition of two such extensions.
* `monomial_map`: an increasing map takes monomials to monomials.
* `coeff_relabel_mono`: a coefficient after `relabel f`, for an increasing map `f`, is a coefficient
  before it.
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann

variable {J : Type*} [LinearOrder J]

/-- Extending the generators along two injective maps, one after the other. -/
theorem ext_ext {J₁ J₂ : Type*} [Finite J₁] {f : J₁ → J₂} {g : J₂ → J} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : Grassmann J₁) : ext g (ext f x) = ext (g ∘ f) x := by
  classical
  have := Fintype.ofFinite J₁
  have he : (ext g).comp (ext f) = ext (g ∘ f) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ J₁).ext fun i => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply,
      ext_ι, extLin_single hf, extLin_single hg, extLin_single (hg.comp hf), Function.comp_apply]
  exact DFunLike.congr_fun he x

/-- An increasing map of the generators sends monomials to monomials. -/
theorem monomial_map [Fintype J] {J' : Type*} [LinearOrder J'] [Fintype J'] (f : J ↪ J')
    (hf : StrictMono f) (I : Finset J) : monomial (I.map f) = ext f (monomial I) := by
  rw [monomial_sorted, monomial_sorted, ← (hf.strictMonoOn (s := I)).map_finsetSort, map_list_prod,
    List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => (ext_θ f.injective i).symm)

/-- **A coefficient after a relabelling** along an increasing map of the generators. -/
theorem coeff_relabel_mono {A B : Type} [LinearOrder A] [Fintype A] [LinearOrder B] [Fintype B]
    {g : A → B} (hg : StrictMono g) {I : Finset A} {J : Finset B}
    (h : ∀ b, b ∈ J ↔ ∃ a ∈ I, g a = b) (y : Grassmann B) : coeff I (relabel g y) = coeff J y := by
  classical
  obtain rfl : J = I.map ⟨g, hg.injective⟩ := by ext b; simp [h]
  have h1 := eq_mul_coeff_of_scale (coeff I ∘ₗ (relabel g).toLinearMap) (I.map ⟨g, hg.injective⟩)
    (fun κ _ a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [relabel_scale, coeff_scale, Finset.prod_map]
      rfl) y
  have h2 : relabel g (monomial (I.map ⟨g, hg.injective⟩)) = monomial I := by
    rw [monomial_map _ hg]
    exact relabel_ext ⟨g, hg.injective⟩ _
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h2] at h1
  rw [h1]
  simp [coeff]

end HTProof.Grassmann
end

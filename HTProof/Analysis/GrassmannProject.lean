module

public import HTProof.Analysis.GrassmannExt

/-!
# Projection in top relative degree

Layer A. If a functional has weight N under scaling a subset of the
generators, it sees only their components in a product of N vectors.
-/

@[expose] public section

namespace HTProof.Grassmann

open Filter Topology

variable {J J₁ : Type*} {f : J₁ → J}

theorem ext_θ [LinearOrder J] [LinearOrder J₁] (hf : Function.Injective f) (i : J₁) :
    ext f (θ i) = θ (f i) := by
  rw [θ, ext_ι, extLin_single hf]
  rfl

/-- The extension of an ordered product of generators. -/
theorem ext_θ_list {J K : Type*} [LinearOrder J] [LinearOrder K] {f : J → K}
    (hf : Function.Injective f) (l : List J) :
    Grassmann.ext f (l.map θ).prod = ((l.map f).map θ).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, ext_θ hf]

/-- Two ordered products of generators commute up to the sign of the numbers of factors. -/
theorem commute_θ_lists {J : Type*} [LinearOrder J] (l l' : List J) :
    (l.map θ).prod * (l'.map θ).prod =
      (-1 : ℂ) ^ (l.length * l'.length) • ((l'.map θ).prod * (l.map θ).prod) := by
  unfold θ
  simpa only [List.map_map, List.length_map, Function.comp_def] using
    prod_mul_prod_comm (l.map fun j => Pi.single j (1 : ℂ))
      (l'.map fun j => Pi.single j (1 : ℂ))

theorem apply_prod_project {ι : Type*} [DecidableEq ι] (hf : Function.Injective f)
    (L : Grassmann J →ₗ[ℂ] ℂ) (l : List ι) (hl : l.Nodup)
    (hL : ∀ (s : ℂ) x, L (scale (Function.extend f (fun _ => s) (1 : J → ℂ)) x) =
      s ^ l.length * L x) (u : ι → J → ℂ) (w : ι → J₁ → ℂ)
    (hw : ∀ i j, u i (f j) = w i j) :
    L (l.map (fun i => ExteriorAlgebra.ι ℂ (u i))).prod =
      L (ext f (l.map (fun i => ExteriorAlgebra.ι ℂ (w i))).prod) := by
  let A := fun i => extLin f (w i)
  let B := fun i => u i - A i
  let F := fun r : ℂ => L (l.map (fun i => ExteriorAlgebra.ι ℂ (A i + r • B i))).prod
  have hc : Continuous F := by
    unfold F
    simp_rw [apply_prod_map_ι_add_smul L l hl A B (fun _ => _), Finset.prod_const]
    fun_prop
  have he (r : ℂ) (hr : r ≠ 0) : F r = L (l.map (fun i => ExteriorAlgebra.ι ℂ (u i))).prod := by
    let κ := Function.extend f (fun _ => r⁻¹) (1 : J → ℂ)
    have hk (i : ι) : A i + r • B i = r • (κ * u i) := by
      funext j
      by_cases hj : ∃ a, f a = j
      · obtain ⟨a, rfl⟩ := hj
        simp only [A, B, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
          extLin_apply hf, hw, κ, hf.extend_apply, smul_eq_mul]
        field_simp
        ring
      · have h0 : A i j = 0 := extLin_apply_of_notMem _ _ fun a ha => hj ⟨a, ha⟩
        simp [B, κ, h0, Function.extend_apply' _ _ _ hj]
    have hprod : (l.map (fun i => ExteriorAlgebra.ι ℂ (κ * u i))).prod =
        scale κ (l.map (fun i => ExteriorAlgebra.ι ℂ (u i))).prod := by
      rw [map_list_prod, List.map_map]
      simp only [Function.comp_def, scale_ι]
    unfold F
    simp only [hk, map_smul]
    rw [prod_map_smul' l (fun _ => r), map_smul, hprod, hL, smul_eq_mul, List.map_const',
      List.prod_replicate, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]
  have h : Tendsto F (𝓝[≠] 0) (𝓝 (L (l.map (fun i => ExteriorAlgebra.ι ℂ (u i))).prod)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => (he r hr).symm)
  rw [ext_prod_map_ι]
  simpa only [F, A, zero_smul, add_zero] using
    tendsto_nhds_unique h (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end HTProof.Grassmann

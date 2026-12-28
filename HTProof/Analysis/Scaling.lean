module

public import HTProof.Analysis.Dilation
public import HTProof.Analysis.FibreIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Diagonal scalings of the generators, and scalar changes of variables

Layer A of `SPEC.md`: no graph and no field appears here.

`Grassmann.scale κ` multiplies the generator `θ j` by `κ j`. It passes through contractions and
Berezin integration with the factors of the generators which are integrated
(`Grassmann.berezin_scale`). The integral of a function with values in a Grassmann algebra
commutes with dilations (`Grassmann.integral_dilate`) and changes by the Jacobian under
`x ↦ r x` (`Grassmann.integral_comp_smul`).
-/

@[expose] public section

namespace HTProof

namespace Grassmann

variable {J : Type*}

/-- The diagonal scaling of the generators: the algebra map with `θ j ↦ κ j θ j`. -/
noncomputable def scale (κ : J → ℂ) : Grassmann J →ₐ[ℂ] Grassmann J :=
  ExteriorAlgebra.map (LinearMap.mulLeft ℂ κ)

/-- Scalars come out of an ordered product. -/
theorem prod_map_smul' {ι' : Type*} (l : List ι') (r : ι' → ℂ) (u : ι' → Grassmann J) :
    (l.map fun i => r i • u i).prod = (l.map r).prod • (l.map u).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, smul_mul_smul_comm]

theorem scale_ι (κ v : J → ℂ) :
    scale κ (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (κ * v) := by
  simp [scale, ExteriorAlgebra.map_apply_ι]

/-- A contraction after a scaling is the scaling after the contraction, times the factor of
the generator. -/
theorem contract_scale (κ : J → ℂ) (j : J) (a : Grassmann J) :
    contract j (scale κ a) = κ j • scale κ (contract j a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : contract j (algebraMap ℂ (Grassmann J) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ r
    rw [AlgHom.commutes, h1, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | ι_mul x v hx =>
    have e1 : scale κ (ExteriorAlgebra.ι ℂ v * x)
        = ExteriorAlgebra.ι ℂ (κ * v) * scale κ x := by
      rw [map_mul (scale κ), scale_ι]
    have e2 : scale κ (ExteriorAlgebra.ι ℂ v * contract j x)
        = ExteriorAlgebra.ι ℂ (κ * v) * scale κ (contract j x) := by
      rw [map_mul (scale κ), scale_ι]
    change contract j (scale κ (ExteriorAlgebra.ι ℂ v * x))
      = κ j • scale κ (contract j (ExteriorAlgebra.ι ℂ v * x))
    rw [e1, contract_ι_mul, hx, contract_ι_mul, map_sub, map_smul, e2]
    simp only [Pi.mul_apply, mul_smul_comm, smul_sub, smul_smul]

/-- Berezin integration after a scaling: the scaling comes out with the product of the factors
of the generators of the list. -/
theorem berezin_scale (κ : J → ℂ) (l : List J) (a : Grassmann J) :
    berezin l (scale κ a) = (l.map κ).prod • scale κ (berezin l a) := by
  induction l generalizing a with
  | nil => simp [berezin]
  | cons i l ih =>
    simp only [berezin, LinearMap.comp_apply, List.map_cons, List.prod_cons]
    rw [contract_scale, map_smul, ih, smul_smul]

/-- The scaling of an ordered product of vectors. -/
theorem scale_prod (κ : J → ℂ) (l : List (J → ℂ)) :
    scale κ ((l.map (ExteriorAlgebra.ι ℂ)).prod)
      = ((l.map fun v => κ * v).map (ExteriorAlgebra.ι ℂ)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun v _ => scale_ι κ v

section Relabel

variable {J' : Type*}

/-- The relabelling of the generators along a map `r : J → J'` of the indices: the algebra map
which sends a vector `v` to `v ∘ r`. For a bijection `r` it sends `θ (r j)` to `θ j`. -/
noncomputable def relabel (r : J → J') : Grassmann J' →ₐ[ℂ] Grassmann J :=
  ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ r)

theorem relabel_ι (r : J → J') (v : J' → ℂ) :
    relabel r (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (v ∘ r) := by
  simp only [relabel, ExteriorAlgebra.map_apply_ι]
  rfl

/-- A contraction after a relabelling is the relabelling after the contraction with the
corresponding generator. -/
theorem contract_relabel (r : J → J') (j : J) (a : Grassmann J') :
    contract j (relabel r a) = relabel r (contract (r j) a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    have h1 : contract j (algebraMap ℂ (Grassmann J) c) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ c
    have h2 : contract (r j) (algebraMap ℂ (Grassmann J') c) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ c
    rw [AlgHom.commutes, h1, h2, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    have e1 : relabel r (ExteriorAlgebra.ι ℂ v * x)
        = ExteriorAlgebra.ι ℂ (v ∘ r) * relabel r x := by
      rw [map_mul (relabel r), relabel_ι]
    have e2 : relabel r (ExteriorAlgebra.ι ℂ v * contract (r j) x)
        = ExteriorAlgebra.ι ℂ (v ∘ r) * relabel r (contract (r j) x) := by
      rw [map_mul (relabel r), relabel_ι]
    change contract j (relabel r (ExteriorAlgebra.ι ℂ v * x))
      = relabel r (contract (r j) (ExteriorAlgebra.ι ℂ v * x))
    rw [e1, contract_ι_mul, hx, contract_ι_mul, map_sub, map_smul, e2]
    rfl

/-- Berezin integration after a relabelling. -/
theorem berezin_relabel (r : J → J') (l : List J) (a : Grassmann J') :
    berezin l (relabel r a) = relabel r (berezin (l.map r) a) := by
  induction l generalizing a with
  | nil => simp [berezin]
  | cons i l ih =>
    simp only [berezin, LinearMap.comp_apply, List.map_cons]
    rw [contract_relabel, ih]

end Relabel

variable [LinearOrder J] [Fintype J]

/-- The scaling multiplies a monomial by the product of the factors of its generators. -/
theorem scale_monomial (κ : J → ℂ) (I : Finset J) :
    scale κ (monomial I) = (∏ j ∈ I, κ j) • monomial I := by
  have h := ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ J) (rfl : I.card = I.card)
  change monomial I = ExteriorAlgebra.ιMulti ℂ I.card
    ((Pi.basisFun ℂ J) ∘ (I.orderEmbOfFin rfl)) at h
  rw [ExteriorAlgebra.ιMulti_apply] at h
  have hκ : ∀ j : J, scale κ (ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ J) j))
      = κ j • ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ J) j) := fun j => by
    rw [scale_ι, ← map_smul]
    congr 1
    funext k
    simp only [Pi.basisFun_apply, Pi.mul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · simp
  have hprod : ∏ i : Fin I.card, κ (I.orderEmbOfFin rfl i) = ∏ j ∈ I, κ j := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ I rfl]
    rw [Finset.prod_map]
    rfl
  rw [h, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hκ]
  rw [List.ofFn_eq_map, prod_map_smul', ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    List.prod_ofFn, hprod]

/-- The coefficients after a scaling of the generators. -/
theorem coeff_scale (κ : J → ℂ) (I : Finset J) (a : Grassmann J) :
    coeff I (scale κ a) = (∏ j ∈ I, κ j) * coeff I a :=
  coeff_of_diagonal (scale κ).toLinearMap _ (scale_monomial κ) I a

/-- Two dilations with inverse factors compose to the identity. -/
theorem dilate_dilate_of_mul_eq_one {c c' : ℂ} (h : c * c' = 1) (a : Grassmann J) :
    dilate c (dilate c' a) = a := by
  refine monomial.ext_elem fun I => ?_
  change coeff I (dilate c (dilate c' a)) = coeff I a
  rw [coeff_dilate, coeff_dilate, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

/-- A dilation commutes with the integral. No integrability is needed. -/
theorem integral_dilate {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (c : ℂ)
    (f : X → Grassmann J) :
    integral μ (fun x => dilate c (f x)) = dilate c (integral μ f) := by
  refine monomial.ext_elem fun I => ?_
  change coeff I (integral μ fun x => dilate c (f x)) = coeff I (dilate c (integral μ f))
  rw [coeff_integral, coeff_dilate, coeff_integral]
  simp only [coeff_dilate]
  exact MeasureTheory.integral_const_mul _ _

/-- The integral after the change of variables `x ↦ r x`. No integrability is needed. -/
theorem integral_comp_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] (μ : MeasureTheory.Measure X)
    [μ.IsAddHaarMeasure] (f : X → Grassmann J) (r : ℝ) :
    integral μ (fun x => f (r • x))
      = ((|(r ^ Module.finrank ℝ X)⁻¹| : ℝ) : ℂ) • integral μ f := by
  have h : ∀ I, ∫ x, coeff I (f (r • x)) ∂μ
      = |(r ^ Module.finrank ℝ X)⁻¹| • ∫ x, coeff I (f x) ∂μ := fun I =>
    MeasureTheory.Measure.integral_comp_smul μ (fun x => coeff I (f x)) r
  simp only [integral, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Complex.real_smul, smul_smul]

end Grassmann

end HTProof

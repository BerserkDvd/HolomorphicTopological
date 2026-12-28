module

public import Mathlib.MeasureTheory.Integral.Pi
public import HTProof.Analysis.Growth

/-!
# Integrals of ordered products

Layer A. An ordered product of elements of a Grassmann algebra, each depending on its own variable,
is integrated factor by factor. The coefficients have to be integrable.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1000000

namespace HTProof.Grassmann

open MeasureTheory Filter Topology
open scoped Classical

variable {J : Type*} [LinearOrder J] [Fintype J]

theorem ordered_product_expansion {m : ℕ} (v : Fin m → Grassmann J) :
    (List.ofFn v).prod =
      ∑ u : Fin m → Finset J, (∏ i, coeff (u i) (v i)) •
        (List.ofFn fun i => monomial (u i)).prod := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,← monomial.sum_repr (v 0),ih (fun i => v i.succ)]
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm]
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Finset J)).sum_comp
      (fun u => (∏ i, coeff (u i) (v i)) • (List.ofFn fun i => monomial (u i)).prod),
      Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun u _ => ?_
    simp [Fin.consEquiv,Fin.prod_univ_succ,List.ofFn_succ,coeff,Module.Basis.coord_apply]

theorem linear_ordered_product {m : ℕ} (L : Grassmann J →ₗ[ℂ] ℂ)
    (X : Grassmann J) (v : Fin m → Grassmann J) :
    L (X * (List.ofFn v).prod) =
      ∑ u : Fin m → Finset J, (∏ i, coeff (u i) (v i)) *
        L (X * (List.ofFn fun i => monomial (u i)).prod) := by
  rw [ordered_product_expansion]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]

variable {E : Type*} [MeasurableSpace E] {m : ℕ} (μ : Fin m → Measure E) [∀ i, SigmaFinite (μ i)]
  (v : Fin m → E → Grassmann J) (hv : ∀ i I, Integrable (fun x => coeff I (v i x)) (μ i))
include hv in
theorem ordered_product_integral (L : Grassmann J →ₗ[ℂ] ℂ) (X : Grassmann J) :
    (∫ x : Fin m → E, L (X * (List.ofFn fun i => v i (x i)).prod) ∂(Measure.pi μ)) =
      L (X * (List.ofFn fun i => Grassmann.integral (μ i) (v i)).prod) := by
  have he : (fun x : Fin m → E => L (X * (List.ofFn fun i => v i (x i)).prod)) =
      fun x => ∑ u : Fin m → Finset J, (∏ i, coeff (u i) (v i (x i))) *
        L (X * (List.ofFn fun i => monomial (u i)).prod) :=
    funext fun x => linear_ordered_product L X (fun i => v i (x i))
  let F (u : Fin m → Finset J) (x : Fin m → E) :=
    (∏ i, coeff (u i) (v i (x i))) * L (X * (List.ofFn fun i => monomial (u i)).prod)
  have hi (u : Fin m → Finset J) : Integrable (F u) (Measure.pi μ) :=
    (Integrable.fintype_prod (fun i => hv i (u i))).mul_const _
  calc
    _ = ∫ x, ∑ u, F u x ∂(Measure.pi μ) := congrArg (fun f : (Fin m → E) → ℂ => ∫ x, f x ∂(Measure.pi μ)) he
    _ = ∑ u, ∫ x, F u x ∂(Measure.pi μ) := integral_finsetSum _ fun u _ => hi u
    _ = ∑ u : Fin m → Finset J, (∏ i, coeff (u i) (Grassmann.integral (μ i) (v i))) *
        L (X * (List.ofFn fun i => monomial (u i)).prod) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold F
      rw [integral_mul_const,integral_fintype_prod_eq_prod (μ := μ) (fun i x => coeff (u i) (v i x))]
      simp only [coeff_integral]
    _ = _ := (linear_ordered_product L X (fun i => Grassmann.integral (μ i) (v i))).symm

end HTProof.Grassmann

namespace HTProof.Grassmann

open MeasureTheory
open scoped Classical

variable {J E : Type*} [LinearOrder J] [Fintype J] [MeasurableSpace E]
variable {m : ℕ} (μ : Fin m → Measure E) [∀ i, SigmaFinite (μ i)]

theorem ordered_mark_product_integral (L : Grassmann J →ₗ[ℂ] ℂ) (X : Grassmann J)
    (e : Fin (m+1)) (c : E) (v : Fin (m+1) → E → Grassmann J)
    (hv : ∀ i I, Integrable (fun u => coeff I (v (e.succAbove i) u)) (μ i)) :
    (∫ t : Fin m → E, L (X * (List.ofFn fun j => v j
      (Fin.insertNth (α := fun _ => E) e c t j)).prod) ∂(Measure.pi μ)) =
      L (X * (List.ofFn (Fin.insertNth (α := fun _ => Grassmann J) e (v e c)
        (fun i => Grassmann.integral (μ i) (v (e.succAbove i))))).prod) := by
  let F (u : Fin (m+1) → Finset J) (t : Fin m → E) :=
    (∏ i, coeff (u (e.succAbove i)) (v (e.succAbove i) (t i))) *
      (coeff (u e) (v e c) * L (X * (List.ofFn fun j => monomial (u j)).prod))
  have he (t : Fin m → E) :
      L (X * (List.ofFn fun j => v j (Fin.insertNth (α := fun _ => E) e c t j)).prod) =
      ∑ u, F u t := by
    rw [linear_ordered_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.prod_univ_succAbove _ e]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,F]
    ring
  have hi (u : Fin (m+1) → Finset J) : Integrable (F u) (Measure.pi μ) :=
    (Integrable.fintype_prod (fun i => hv i (u (e.succAbove i)))).mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun u _ => hi u),linear_ordered_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold F
  rw [integral_mul_const,integral_fintype_prod_eq_prod (μ := μ) (fun i x => coeff (u (e.succAbove i)) (v (e.succAbove i) x)),
    Fin.prod_univ_succAbove _ e]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,coeff_integral]
  ring

end HTProof.Grassmann

namespace HTProof

open MeasureTheory Set

variable {X M N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup N]
  [NormedSpace ℝ N] [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- A continuous parametrization of a compact base preserves the
uniform Gaussian bound. The measure on the new base need not be
the restriction of the original parameter measure. -/
theorem Gauss1.integrable_product_param {U : Set M} {K : Set N}
    {f : X × M → ℂ} (hf : Gauss1 U f) (ψ : N → M) (hψ : Continuous ψ)
    (hK : IsCompact K) (hk : MapsTo ψ K U)
    (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure N) [IsLocallyFiniteMeasure ν] :
    Integrable (fun p : X × N => f (p.1,ψ p.2)) (μ.prod (ν.restrict K)) := by
  obtain ⟨B,c,C,hc,he⟩ := (hf.2 (ψ '' K) (hK.image hψ) (image_subset_iff.mpr hk)).1
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) K ν :=
    continuousOn_const.integrableOn_compact hK
  have h := ((integrable_exp_norm μ B hc).const_mul C).mul_prod h1
  have hcont : ContinuousOn (fun p : X × N => f (p.1,ψ p.2)) (univ ×ˢ K) :=
    fun p hp => ((hf.1 p.1 (ψ p.2) (hk hp.2)).continuousAt.comp (f := fun z : X × N => (z.1,ψ z.2))
      (continuous_fst.prodMk (hψ.comp continuous_snd)).continuousAt).continuousWithinAt
  refine h.mono' ?_ ?_
  · rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod hK.measurableSet)
  · rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hK.measurableSet)] with p hp
    simpa only [mul_one] using he p.1 (ψ p.2) (mem_image_of_mem _ hp.2)

end HTProof

end

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The integral of a family of homogeneous polynomials

Layer A of `SPEC.md`: no graph and no field appears here.

* `exists_finset_eval_of_separating`: on a finite-dimensional space, a linear functional is a
  finite combination of functionals of a family which separates the points.
* `exists_integral_polynomial`: if `P y` is a homogeneous polynomial of degree `N` for every
  `y`, and its value at each point is an integrable function of `y`, then the integral of the
  values is the value of a homogeneous polynomial of degree `N`. Its coefficients are finite
  combinations of the integrals of the values.
-/

@[expose] public section

namespace HTProof

open MeasureTheory

/-- On a finite-dimensional space, every linear functional is a finite combination of the
functionals of a family which separates the points. -/
theorem exists_finset_eval_of_separating {V X : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ev : X → Module.Dual ℂ V)
    (hsep : ∀ v : V, (∀ x, ev x v = 0) → v = 0) (φ : Module.Dual ℂ V) :
    ∃ (s : Finset X) (c : X → ℂ), φ = ∑ x ∈ s, c x • ev x := by
  have htop : Submodule.span ℂ (Set.range ev) = ⊤ := by
    have hco : (Submodule.span ℂ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      exact (Submodule.mem_bot ℂ).mpr
        (hsep v fun x => hv (ev x) (Submodule.subset_span ⟨x, rfl⟩))
    have h := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span ℂ (Set.range ev))
    rw [hco, Submodule.dualAnnihilator_bot] at h
    exact h.symm
  have hmem : φ ∈ Submodule.span ℂ (Set.range ev) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  exact ⟨c.support, c, hc.symm⟩

/-- A linear functional on polynomials, restricted to a single homogeneous degree,
is given by a finite sum of evaluations. The points and weights work for every
polynomial of that degree. -/
theorem exists_eval_sum_homogeneous {σ : Type*} [Fintype σ] (N : ℕ)
    (φ : Module.Dual ℂ (MvPolynomial σ ℂ)) :
    ∃ (s : Finset (σ → ℂ)) (c : (σ → ℂ) → ℂ), ∀ P : MvPolynomial σ ℂ,
      P.IsHomogeneous N → φ P = ∑ x ∈ s, c x * MvPolynomial.eval x P := by
  let V := MvPolynomial.homogeneousSubmodule σ ℂ N
  have : Module.Finite ℂ V := Module.Finite.iff_fg.mpr
    (MvPolynomial.homogeneousSubmodule_fg σ ℂ N)
  let ev : (σ → ℂ) → Module.Dual ℂ V :=
    fun x => (MvPolynomial.aeval x).toLinearMap.comp V.subtype
  have heval (x : σ → ℂ) (p : V) : ev x p = MvPolynomial.eval x p.val := by
    change MvPolynomial.aeval x p.val = _
    rw [MvPolynomial.aeval_eq_eval]
  have hsep : ∀ p : V, (∀ x, ev x p = 0) → p = 0 := by
    intro p h
    refine Subtype.ext (MvPolynomial.funext fun x => ?_)
    rw [← heval, h, Submodule.coe_zero, map_zero]
  obtain ⟨s, c, hc⟩ := exists_finset_eval_of_separating ev hsep (φ.comp V.subtype)
  refine ⟨s, c, fun P hP => ?_⟩
  let p : V := ⟨P, by unfold V; rwa [MvPolynomial.mem_homogeneousSubmodule]⟩
  change (φ.comp V.subtype) p = _
  rw [hc, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [LinearMap.smul_apply, heval, smul_eq_mul]

/-- **The integral of a family of homogeneous polynomials is a homogeneous polynomial.** -/
theorem exists_integral_polynomial {Y σ : Type*} [MeasurableSpace Y] [Fintype σ]
    (μ : Measure Y) (N : ℕ) (P : Y → MvPolynomial σ ℂ) (hP : ∀ y, (P y).IsHomogeneous N)
    (hint : ∀ v : σ → ℂ, Integrable (fun y => MvPolynomial.eval v (P y)) μ) :
    ∃ Q : MvPolynomial σ ℂ, Q.IsHomogeneous N ∧
      ∀ v : σ → ℂ, ∫ y, MvPolynomial.eval v (P y) ∂μ = MvPolynomial.eval v Q := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (MvPolynomial σ ℂ),
      V = MvPolynomial.homogeneousSubmodule σ ℂ N := ⟨_, rfl⟩
  have hmemV : ∀ p : MvPolynomial σ ℂ, p ∈ V ↔ p.IsHomogeneous N := fun p => by
    rw [hV, MvPolynomial.mem_homogeneousSubmodule]
  have hfin : Module.Finite ℂ V := by
    rw [hV]
    exact Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ ℂ N)
  -- the evaluations as functionals
  obtain ⟨evL, hevL⟩ : ∃ evL : (σ → ℂ) → MvPolynomial σ ℂ →ₗ[ℂ] ℂ,
      ∀ x p, evL x p = MvPolynomial.eval x p :=
    ⟨fun x => { toFun := fun p => MvPolynomial.eval x p
                map_add' := fun p p' => map_add _ p p'
                map_smul' := fun c p => by simp [MvPolynomial.smul_eval] }, fun x p => rfl⟩
  have hsep : ∀ p : V, (∀ x, ((evL x).comp V.subtype) p = 0) → p = 0 := by
    intro p h
    refine Subtype.ext (MvPolynomial.funext fun x => ?_)
    have hx := h x
    rw [LinearMap.comp_apply, hevL] at hx
    rw [Submodule.coe_zero, map_zero]
    exact hx
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :=
    ⟨Module.finBasis ℂ V⟩
  choose s c hc using fun i => exists_finset_eval_of_separating
    (fun x => (evL x).comp V.subtype) hsep (b.coord i)
  -- every element of `V` in terms of its values
  have hkey : ∀ p : V, (p : MvPolynomial σ ℂ)
      = ∑ i, (∑ x ∈ s i, c i x * MvPolynomial.eval x (p : MvPolynomial σ ℂ))
        • (b i : MvPolynomial σ ℂ) := by
    intro p
    have hrepr : ∀ i, b.repr p i
        = ∑ x ∈ s i, c i x * MvPolynomial.eval x (p : MvPolynomial σ ℂ) := by
      intro i
      have h2 : b.repr p i = b.coord i p := rfl
      rw [h2, hc i, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LinearMap.smul_apply, LinearMap.comp_apply, hevL, smul_eq_mul]
      rfl
    calc (p : MvPolynomial σ ℂ) = V.subtype (∑ i, b.repr p i • b i) := by
          rw [b.sum_repr p]
          rfl
      _ = ∑ i, b.repr p i • (b i : MvPolynomial σ ℂ) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
      _ = ∑ i, (∑ x ∈ s i, c i x * MvPolynomial.eval x (p : MvPolynomial σ ℂ))
            • (b i : MvPolynomial σ ℂ) :=
          Finset.sum_congr rfl fun i _ => by rw [hrepr i]
  refine ⟨∑ i, (∑ x ∈ s i, c i x * ∫ y, MvPolynomial.eval x (P y) ∂μ)
      • (b i : MvPolynomial σ ℂ), ?_, fun v => ?_⟩
  · rw [← hmemV]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  · have hpt : ∀ y, MvPolynomial.eval v (P y)
        = ∑ i, (∑ x ∈ s i, c i x * MvPolynomial.eval x (P y))
          * MvPolynomial.eval v (b i : MvPolynomial σ ℂ) := by
      intro y
      have h := congrArg (MvPolynomial.eval v) (hkey ⟨P y, (hmemV _).mpr (hP y)⟩)
      rw [map_sum] at h
      simp only [MvPolynomial.smul_eval] at h
      exact h
    have hi1 : ∀ i, Integrable (fun y => ∑ x ∈ s i, c i x * MvPolynomial.eval x (P y)) μ :=
      fun i => integrable_finsetSum _ fun x _ => (hint x).const_mul _
    simp only [hpt]
    rw [integral_finsetSum _ fun i _ => (hi1 i).mul_const _, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_finsetSum _ fun x _ => (hint x).const_mul _,
      MvPolynomial.smul_eval]
    congr 1
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

end HTProof

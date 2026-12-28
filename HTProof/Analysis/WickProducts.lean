module

public import HTProof.Analysis.CoeffHomogeneous
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Ordered products of odd elements: signs and integrals

Layer A of `SPEC.md`: no graph and no field appears here. The signs of reordered products come from
the parities of the factors (`Wick.HasParity`). `Wick.map_split` splits off one generator from the
image of an element under a linear substitution. `Wick.integral_multilinear` says that the integral
of an ordered product of functions of independent variables is the ordered product of the integrals.
-/

@[expose] public section

namespace HTProof.Wick

open Grassmann MeasureTheory

variable {J J' : Type*} {m q : ℕ} {u : Grassmann J}

/-- A dilation commutes with a linear substitution of the generators. -/
theorem dilate_map (f : (J → ℂ) →ₗ[ℂ] (J' → ℂ)) (c : ℂ) (u : Grassmann J) :
    dilate c (ExteriorAlgebra.map f u) = ExteriorAlgebra.map f (dilate c u) :=
  DFunLike.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp [dilate_ι]) :
    (dilate c).comp (ExteriorAlgebra.map f) = (ExteriorAlgebra.map f).comp (dilate c)) u

/-- A vector passes an element at the cost of the change of sign of all generators. -/
theorem ι_mul_dilate (v : J → ℂ) (u : Grassmann J) :
    ExteriorAlgebra.ι ℂ v * u = dilate (-1) u * ExteriorAlgebra.ι ℂ v := by
  have h : (dilate (-1) : Grassmann J →ₐ[ℂ] Grassmann J) = involute :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun v => (dilate_ι _ v).trans
      ((neg_one_smul ℂ _).trans (CliffordAlgebra.involute_ι v).symm))
  rw [ι_mul, h]

/-- The element `u` is even or odd, with the parity of `q`: the scaling of all generators by a sign
`c` multiplies it by `c ^ q`. -/
def HasParity (q : ℕ) (u : Grassmann J) : Prop := ∀ c : ℂ, c * c = 1 → dilate c u = c ^ q • u

namespace HasParity

theorem map (hu : HasParity q u) (f : (J → ℂ) →ₗ[ℂ] (J' → ℂ)) :
    HasParity q (ExteriorAlgebra.map f u) := fun c hc => by rw [dilate_map, hu c hc, map_smul]

theorem contract (hu : HasParity q u) (j : J) : HasParity (q + 1) (contract j u) := fun c hc => by
  have h := contract_dilate c j u
  rw [hu c hc, map_smul] at h
  rw [pow_succ', mul_smul, h, smul_smul, hc, one_smul]

theorem prod_ofFn {q : Fin m → ℕ} {u : Fin m → Grassmann J} (hu : ∀ j, HasParity (q j) (u j)) :
    HasParity (∑ j, q j) (List.ofFn u).prod := fun c hc => by
  rw [map_list_prod, List.map_ofFn, show dilate c ∘ u = fun j => c ^ q j • u j from
    funext fun j => hu j c hc, ← Finset.prod_pow_eq_pow_sum]
  exact (MultilinearMap.mkPiAlgebraFin ℂ m _).map_smul_univ _ u

theorem θ_mul [LinearOrder J] (hu : HasParity q u) (j : J) :
    θ j * u = (-1 : ℂ) ^ q • (u * θ j) := by
  rw [θ, ι_mul_dilate, hu (-1) (by norm_num), smul_mul_assoc]

/-- **Moving the generators to the right** in an ordered product of the `θ (t j) * u j`. -/
theorem prod_θ_mul [LinearOrder J] (t : Fin m → J) {q : Fin m → ℕ} {u : Fin m → Grassmann J}
    (hu : ∀ j, HasParity (q j) (u j)) :
    (List.ofFn fun j => θ (t j) * u j).prod = (-1 : ℂ) ^ (∑ j, (j.val + 1) * q j) •
      ((List.ofFn u).prod * (List.ofFn fun j => θ (t j)).prod) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (prod_ofFn hu).θ_mul (t 0)
    simp only [List.ofFn_succ, List.prod_cons] at h ⊢
    rw [ih (fun j => t j.succ) fun j => hu j.succ, mul_smul_comm, mul_assoc, ← mul_assoc (u 0),
      ← mul_assoc, h, smul_mul_assoc, smul_smul, ← pow_add, mul_assoc _ (θ (t 0))]
    simp [Fin.sum_univ_succ, add_mul, Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm]

variable {L : Grassmann J →ₗ[ℂ] ℂ} {N : ℕ} (hL : ∀ x, L (dilate (-1) x) = (-1 : ℂ) ^ N * L x)
include hL

/-- **A product in the other order.** The functional `L` has the parity of `N`, for example the
coefficient of the product of all `N` generators. -/
theorem apply_mul (hu : HasParity q u) (x : Grassmann J) :
    L (x * u) = (-1 : ℂ) ^ (q * (N + 1)) * L (u * x) := by
  have h (u x : Grassmann J) : L (u * x) = L (x * dilate ((-1) ^ (N + 1)) u) := by
    induction u using CliffordAlgebra.induction generalizing x with
    | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
    | ι v =>
      have h1 := hL (x * ExteriorAlgebra.ι ℂ v)
      rw [map_mul (dilate _), dilate_ι, neg_one_smul, mul_neg, ← ι_mul_dilate, map_neg] at h1
      refine (neg_eq_iff_eq_neg.mp h1).trans ?_
      rw [show dilate _ (CliffordAlgebra.ι _ v) = _ from dilate_ι _ v]
      simp [pow_succ]
    | mul u v hu hv => rw [mul_assoc, hu, mul_assoc, hv, map_mul (dilate _), mul_assoc]
    | add u v hu hv => simp only [add_mul, map_add, hu, hv, mul_add]
  rw [h u x, hu _ (by rw [← mul_pow]; simp)]
  simp [← mul_assoc, ← pow_mul, ← mul_pow, mul_comm q]

theorem apply_mul_dilate (hu : HasParity q u) (x : Grassmann J) :
    L (u * dilate (-1) x) = (-1 : ℂ) ^ (q + N) * L (u * x) := by
  rw [pow_add, mul_assoc, ← hL, map_mul (dilate _), hu (-1) (by norm_num)]
  simp [← mul_assoc, ← mul_pow]

end HasParity

section Product

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **An ordered product of sums under a functional.** If `L` vanishes on every product without one
of the factors `w i`, only the product of the `w i` contributes. An algebra map `D i` which fixes
the product expresses that it does not contain `w i`. -/
theorem apply_prod_add (L : A →ₗ[ℂ] ℂ) (X : A) (b w : Fin m → A) (D : Fin m → A →ₐ[ℂ] A)
    (hL : ∀ i x, L (D i x) = 0) (hX : ∀ i, D i X = X) (hb : ∀ i j, D i (b j) = b j)
    (hw : ∀ i j, i ≠ j → D i (w j) = w j) :
    L (X * (List.ofFn fun j => b j + w j).prod) = L (X * (List.ofFn w).prod) := by
  refine (((L ∘ₗ LinearMap.mulLeft ℂ X).compMultilinearMap (.mkPiAlgebraFin ℂ m A)).map_add_univ b
    w).trans ((Finset.sum_eq_single ∅ (fun s _ hs => ?_) (by simp)).trans (by simp))
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have h : D i ∘ s.piecewise b w = s.piecewise b w := funext fun j => by
    by_cases hj : j ∈ s
    · simp [hj, hb]
    · simp [hj, hw i j fun h => hj (h ▸ hi)]
  simpa [map_list_prod, List.map_ofFn, h, hX] using hL i (X * (List.ofFn (s.piecewise b w)).prod)

/-- An element moved from the front of an ordered product to the factor with the index `e`. -/
theorem mul_prod_update (w : A) (P : Fin m → A) (d : ℕ)
    (h : ∀ j, w * P j = (-1 : ℂ) ^ d • (P j * w)) (e : Fin m) : w * (List.ofFn P).prod =
      (-1 : ℂ) ^ (d * e.val) • (List.ofFn (Function.update P e (w * P e))).prod := by
  induction m with
  | zero => exact e.elim0
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    cases e using Fin.cases with
    | zero => simp [mul_assoc]
    | succ i =>
      have h1 := Function.update_comp_eq_of_injective P (Fin.succ_injective m) i (w * P i.succ)
      rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, ih (fun j => P j.succ) (fun j => h _) i,
        show (fun j : Fin m => Function.update P i.succ (w * P i.succ) j.succ) = _ from h1]
      simp [smul_smul, ← pow_add, mul_add, add_comm, (Fin.succ_ne_zero i).symm, Function.comp_def]

end Product

/-- **Splitting a substitution at one generator.** If the substitution `M` of the generators differs
from `N` by the vector `w` in the image of the generator `j`, then `M u` is `N u` plus `w` times `N`
of the contraction of `u` with `j`. -/
theorem map_split (M N : (J → ℂ) →ₗ[ℂ] (J' → ℂ)) (j : J) (w : J' → ℂ)
    (h : ∀ v, M v = N v + v j • w) (u : Grassmann J) : ExteriorAlgebra.map M u =
      ExteriorAlgebra.map N u + ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.map N (contract j u) := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contract, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
  | ι_mul x v hx =>
    have h2 : ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ (N v) =
        -(ExteriorAlgebra.ι ℂ (N v) * ExteriorAlgebra.ι ℂ w) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    change ExteriorAlgebra.map M (ExteriorAlgebra.ι ℂ v * x) = ExteriorAlgebra.map N
      (ExteriorAlgebra.ι ℂ v * x) + _ * ExteriorAlgebra.map N (contract j (_ * x))
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, h, hx, contract_ι_mul, map_sub, map_smul,
      map_add, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, h2, smul_zero, neg_mul, sub_neg_eq_add, add_zero]
    abel

variable [LinearOrder J] [Fintype J]

/-- The monomial of all generators is the product of the generators in increasing order. -/
theorem monomial_univ (l : List J) (hl : l.Pairwise (· < ·)) (h : ∀ j, j ∈ l) :
    monomial (Finset.univ : Finset J) = (l.map θ).prod := by
  have hc : (Finset.univ : Finset J).card = l.length :=
    (congrArg _ (Finset.ext fun j => by simp [h j])).trans (List.toFinset_card_of_nodup hl.nodup)
  rw [monomial_eq_prod_θ _ hc, ← Finset.orderEmbOfFin_unique hc (f := l.get)
    (fun _ => Finset.mem_univ _) hl.sortedLT.strictMono_get]
  exact congrArg List.prod ((List.map_ofFn (g := θ)).symm.trans (congrArg _ (List.ofFn_get l)))

/-- **The integral of a multilinear function of independent variables**, for example of an ordered
product. The integrals of the factors are taken coefficient by coefficient. -/
theorem integral_multilinear (F : (Fin m → Grassmann J) →ₘₗ[ℂ] ℂ) {E : Type*} [MeasurableSpace E]
    (μ : Fin m → Measure E) [∀ i, SigmaFinite (μ i)] (v : Fin m → E → Grassmann J)
    (hv : ∀ i I, Integrable (fun t => coeff I (v i t)) (μ i)) :
    ∫ t, F (fun i => v i (t i)) ∂(Measure.pi μ) = F fun i => Grassmann.integral (μ i) (v i) := by
  have h (a : Fin m → Grassmann J) : F a = ∑ u : Fin m → Finset J,
      (∏ i, coeff (u i) (a i)) * F fun i => monomial (u i) := by
    conv_lhs => rw [show a = fun i => ∑ I, coeff I (a i) • monomial I from
      funext fun i => (monomial.sum_repr (a i)).symm, F.map_sum]
    exact Finset.sum_congr rfl fun u _ => F.map_smul_univ _ _
  have hi (u : Fin m → Finset J) : Integrable (fun t : Fin m → E =>
      (∏ i, coeff (u i) (v i (t i))) * F fun i => monomial (u i)) (Measure.pi μ) :=
    (Integrable.fintype_prod (f := fun i t => coeff (u i) (v i t)) fun i => hv i (u i)).mul_const _
  rw [h, funext fun t : Fin m → E => h fun i => v i (t i), integral_finsetSum _ fun u _ => hi u]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_mul_const, integral_fintype_prod_eq_prod (μ := μ) fun i t => coeff (u i) (v i t)]
  simp only [coeff_integral]

end HTProof.Wick

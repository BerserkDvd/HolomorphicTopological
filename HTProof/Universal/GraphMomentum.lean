module

public import HTProof.Analysis.GaussianRecursion
public import HTProof.Universal.GraphPlaneCurrent
public import HTProof.Universal.GraphScalarCollision

/-!
# Gaussian moments of a graph in momentum variables

Layer U of `SPEC.md`, statement U6. No field appears here. This is used in `GraphLoopVanish.lean`
for the vanishing of loops with two topological directions.

Along an edge `e` a topological coordinate of the positions is a Gaussian variable `s_e`. The
products of distinct `s_e` have the same integrals, up to one common factor, as the products of
`i √t_e p_e`, where `p` is a random real flow without sources on the graph: at every vertex the
incoming and the outgoing `p_e` cancel (`Graph.sMoment_flow`). Both satisfy the reduction of
`Moment.recursion` with the same coefficients. The squares differ, but they do not occur.

The flows are the images, under a projection, of independent Gaussian variables on the edges.
The latter are realized as the positions of a star with one edge for each edge of the graph.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory

variable {n m H T : ℕ}

namespace Graph

section Flow

variable (G : Graph (n + 1) m)

/-- The difference along an edge of a function on the vertices, which is zero at the last
vertex. -/
def along (φ : Fin n → ℝ) (e : Fin m) : ℝ := ∑ v, G.incidence e v * φ v

/-- The projection onto the flows without sources, and the complementary covariance. -/
theorem exists_flow (hG : G.Connected) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    ∃ (φ : Fin m → Fin n → ℝ) (R : Fin m → Fin m → ℝ),
      (∀ e x, ∑ i, G.along (φ e) i * G.along x i / t i = G.along x e) ∧
      (∀ e i, e ≠ i → G.along (φ e) i = -(t e * t i * R i e)) ∧
      (∀ e i, ∑ k, R e k * (t k * R i k) = R e i) ∧
      ∀ v i, ∑ e, G.incidence e v * R e i = 0 := by
  have hs := LinearMap.surjective_of_injective (G.kirchhoff_injective hG ht)
  choose b hb using fun e : Fin m => hs (fun v => (G.incidence e v : ℂ))
  let φ : Fin m → Fin n → ℝ := fun e v => (b e v).re
  have hφ (e : Fin m) (v : Fin n) :
      ∑ i, G.incidence i v * (G.along (φ e) i / t i) = G.incidence e v := by
    have h := congrArg Complex.re (congrFun (hb e) v)
    rw [G.kirchhoff_apply, Complex.re_sum, Complex.ofReal_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, Complex.div_ofReal_re, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
    rfl
  have hc (e : Fin m) (x : Fin n → ℝ) :
      ∑ i, G.along (φ e) i * G.along x i / t i = G.along x e := by
    have h : ∑ v, (∑ i, G.incidence i v * (G.along (φ e) i / t i)) * x v = G.along x e := by
      simp only [hφ]
      rfl
    rw [← h]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [along, along, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [along]
    ring
  have hsym (e i : Fin m) : G.along (φ e) i = G.along (φ i) e := by
    rw [← hc e (φ i), ← hc i (φ e)]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hne (e : Fin m) : t e ≠ 0 := (ht e).ne'
  refine ⟨φ, fun e i => (if e = i then (t e)⁻¹ else 0) - G.along (φ i) e / (t e * t i),
    hc, ?_, ?_, ?_⟩
  · intro e i h
    simp only [h.symm, ↓reduceIte]
    field_simp [hne]
    ring
  · intro e i
    have h := hc e (φ i)
    have hk (k : Fin m) : ((if e = k then (t e)⁻¹ else 0) - G.along (φ k) e / (t e * t k)) *
        (t k * ((if i = k then (t i)⁻¹ else 0) - G.along (φ k) i / (t i * t k))) =
        (if e = k then (if i = k then (t i)⁻¹ else 0) - G.along (φ k) i / (t i * t k) else 0) -
        (if i = k then G.along (φ k) e / (t e * t i) else 0) +
        (t e * t i)⁻¹ * (G.along (φ e) k * G.along (φ i) k / t k) := by
      rw [hsym k e, hsym k i]
      by_cases h₁ : e = k <;> by_cases h₂ : i = k <;> simp only [h₁, h₂, ↓reduceIte] <;>
        field_simp [hne] <;> ring
    simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, h]
    rw [hsym e i]
    by_cases h₁ : e = i
    · subst h₁
      simp only [↓reduceIte]
      field_simp [hne]
      ring
    · have h₂ : i ≠ e := fun h => h₁ h.symm
      simp only [h₁, h₂, ↓reduceIte]
      field_simp [hne]
      ring
  · intro v i
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have h : ∑ e, G.incidence e v * (G.along (φ i) e / (t e * t i)) =
        (∑ e, G.incidence e v * (G.along (φ i) e / t e)) * (t i)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      field_simp [hne]
    rw [h, hφ, sub_self]

end Flow

section Weight

variable (G : Graph (n + 1) m)

/-- Move the vertices in the topological direction `b`. -/
def vary (b : Fin T) (φ : Fin n → ℝ) : Fin n → Space H T := fun v => (0, Pi.single b (φ v))

theorem anchoredDiff_vary (b : Fin T) (φ : Fin n → ℝ) (e : Fin m) :
    G.anchoredDiff (vary (H := H) b φ) e = (0, Pi.single b (G.along φ e)) := by
  rw [G.anchoredDiff_eq_sum]
  refine Prod.ext ?_ (funext fun b' => ?_)
  · simp [vary, Prod.fst_sum]
  · by_cases h : b' = b
    · subst h
      simp [vary, Prod.snd_sum, along]
    · simp [vary, Prod.snd_sum, Pi.single_eq_of_ne h]

theorem quad_vary (x : Fin n → Space H T) (b : Fin T) (φ : Fin n → ℝ) (t : Fin m → ℝ) (r : ℝ) :
    G.quad (x + r • vary b φ) t = G.quad x t +
      r * (2 * ∑ e, G.along φ e * (G.anchoredDiff x e).2 b / t e) +
        r ^ 2 * ∑ e, G.along φ e ^ 2 / t e := by
  have he (e : Fin m) : Space.esq (G.anchoredDiff (x + r • vary b φ) e) =
      Space.esq (G.anchoredDiff x e) + r * (2 * (G.along φ e * (G.anchoredDiff x e).2 b)) +
        r ^ 2 * G.along φ e ^ 2 := by
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, anchoredDiff_vary]
    let u : Fin T → ℝ := Pi.single b (G.along φ e)
    have hb (b' : Fin T) : ((G.anchoredDiff x e).2 b' + r * u b') ^ 2 =
        (G.anchoredDiff x e).2 b' ^ 2 + (Pi.single b
          (r * (2 * (G.along φ e * (G.anchoredDiff x e).2 b)) + r ^ 2 * G.along φ e ^ 2)
          : Fin T → ℝ) b' := by
      by_cases h : b' = b
      · subst h
        simp only [u, Pi.single_eq_same]
        ring
      · simp [u, Pi.single_eq_of_ne h]
    have ha : (G.anchoredDiff x e + r • ((0, Pi.single b (G.along φ e)) : Space H T)) =
        ((G.anchoredDiff x e).1, fun b' => (G.anchoredDiff x e).2 b' + r * u b') :=
      Prod.ext (by simp) rfl
    rw [ha]
    simp only [Space.esq, hb, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, add_assoc]
  simp only [quad, he, add_div, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  · exact Finset.sum_congr rfl fun e _ => by ring

variable {G} {t : Fin m → ℝ}

theorem differentiable_weight (hG : G.Connected) (ht : ∀ e, 0 < t e) :
    Differentiable ℝ fun x : Fin n → Space H T =>
      G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T) := fun x =>
  DifferentiableAt.comp (g := G.anchoredWeight (H := H) (T := T) 0 0) x
    ((G.gauss1_anchoredWeight (H := H) (T := T) hG 0 0).1 x t ht)
    (differentiableAt_id.prodMk (differentiableAt_const t))

theorem fderiv_weight (hG : G.Connected) (ht : ∀ e, 0 < t e) (x : Fin n → Space H T)
    (b : Fin T) (φ : Fin n → ℝ) :
    fderiv ℝ (fun x : Fin n → Space H T =>
        G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)) x (vary b φ) =
      -(((2 * ∑ e, G.along φ e * (G.anchoredDiff x e).2 b / t e : ℝ) : ℂ) *
        G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)) := by
  rw [← (differentiable_weight hG ht x).lineDeriv_eq_fderiv]
  refine HasDerivAt.deriv ?_
  have hw (y : Fin n → Space H T) : G.anchoredWeight 0 0 ((y, t) : GraphSpace n m H T) =
      ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * Complex.exp ((-G.quad y t : ℝ) : ℂ) := by
    rw [G.anchoredWeight_eq, G.anchoredExponent_zero y ht]
  simp only [hw, G.quad_vary]
  generalize hB : (2 * ∑ e, G.along φ e * (G.anchoredDiff x e).2 b / t e) = B
  generalize ∑ e, G.along φ e ^ 2 / t e = C
  have h : HasDerivAt (fun r : ℝ => -(G.quad x t + r * B + r ^ 2 * C)) (-B) 0 := by
    have h₁ := ((((hasDerivAt_id (0 : ℝ)).mul_const B).const_add (G.quad x t)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C)).fun_neg
    simpa only [id, one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_mul,
      add_zero] using h₁
  have h₂ := (h.ofReal_comp.cexp).const_mul (((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m)
  refine h₂.congr_deriv ?_
  simp only [Complex.ofReal_neg, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  ring

end Weight

section Reduction

variable (G : Graph (n + 1) m) {t : Fin m → ℝ}

/-- A topological coordinate of the position along an edge, as a linear function. -/
def coordinate (e : Fin m) (b : Fin T) : (Fin n → Space H T) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) b).comp
    ((ContinuousLinearMap.snd ℝ (Fin H → ℂ) (Fin T → ℝ)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Space H T) e).comp
        G.anchoredDiff)))

theorem coordinate_apply (e : Fin m) (b : Fin T) (x : Fin n → Space H T) :
    G.coordinate e b x = (((G.anchoredDiff x e).2 b : ℝ) : ℂ) := rfl

theorem coordinate_vary (e : Fin m) (b b' : Fin T) (φ : Fin n → ℝ) :
    G.coordinate e b (vary (H := H) b' φ) = if b = b' then (G.along φ e : ℂ) else 0 := by
  rw [coordinate_apply, anchoredDiff_vary]
  by_cases h : b = b'
  · subst h
    simp
  · simp [h]

theorem diff_along (x : Fin n → Space H T) (e : Fin m) (b : Fin T) :
    (G.anchoredDiff x e).2 b = G.along (fun v => (x v).2 b) e := by
  rw [G.anchoredDiff_eq_sum]
  simp [Prod.snd_sum, along]

variable {G}

/-- Products of linear functions are integrable against the weight. -/
theorem integrable_linear (hG : G.Connected) (ht : ∀ e, 0 < t e) {κ : Type*}
    (S : κ → (Fin n → Space H T) →L[ℝ] ℂ) (A : Finset κ) :
    Integrable (fun x : Fin n → Space H T =>
      (∏ i ∈ A, S i x) * G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)) volume := by
  have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG 0 0).mul_poly1
    (Poly1.finset_prod A (fun i p => ((S i).comp (ContinuousLinearMap.fst ℝ _ _)) p)
      fun i _ => Poly1.linear _)
  exact (h.integrable_fibre (μ := volume) ht).congr (.of_forall fun x => mul_comm _ _)

/-- The coefficients which remove two factors from a moment. -/
def reduction (C : Fin m → Fin m → ℝ) (t : Fin m → ℝ) (j i : Fin m × Fin T) : ℂ :=
  if i.2 = j.2 then ((C j.1 i.1 / (2 * Real.sqrt (t j.1) * Real.sqrt (t i.1)) : ℝ) : ℂ) else 0

theorem sMoment_reduce (hG : G.Connected) (ht : ∀ e, 0 < t e) {φ : Fin m → Fin n → ℝ}
    (hφ : ∀ e x, ∑ i, G.along (φ e) i * G.along x i / t i = G.along x e)
    (A : Finset (Fin m × Fin T)) (j : Fin m × Fin T) (hj : j ∉ A) :
    G.sMoment H (insert j A) t =
      ∑ i ∈ A, reduction (fun e => G.along (φ e)) t j i * G.sMoment H (A.erase i) t := by
  let S : Fin m × Fin T → (Fin n → Space H T) →L[ℝ] ℂ := fun i =>
    (Real.sqrt (t i.1))⁻¹ • G.coordinate i.1 i.2
  have hS (i : Fin m × Fin T) (x : Fin n → Space H T) :
      S i x = sCoord i.2 (G.anchoredEdgeMap i.1 ((x, t) : GraphSpace n m H T)) := by
    change (Real.sqrt (t i.1))⁻¹ • (((G.anchoredDiff x i.1).2 i.2 : ℝ) : ℂ) =
      (((G.anchoredDiff x i.1).2 i.2 / Real.sqrt (t i.1) : ℝ) : ℂ)
    rw [Complex.real_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
  have hq (e : Fin m) : Real.sqrt (t e) ≠ 0 := (Real.sqrt_pos.mpr (ht e)).ne'
  have hr (a : ℝ) : 2 * Real.sqrt (t j.1) * (a / Real.sqrt (t j.1)) = 2 * a := by
    field_simp [hq]
  have h := Moment.recursion (μ := (volume : Measure (Fin n → Space H T))) (S := S)
    (differentiable_weight hG ht) (integrable_linear hG ht S)
    (j := j) (v := vary j.2 (φ j.1)) (a := ((2 * Real.sqrt (t j.1) : ℝ) : ℂ)) (fun x => by
      rw [fderiv_weight hG ht]
      simp only [G.diff_along, hφ]
      rw [hS, ← mul_assoc]
      change _ = -(_ * (((G.anchoredDiff x j.1).2 j.2 / Real.sqrt (t j.1) : ℝ) : ℂ) * _)
      rw [← Complex.ofReal_mul, G.diff_along, hr]) hj
  simp only [hS] at h
  change _ * G.sMoment H (insert j A) t = ∑ i ∈ A, _ * G.sMoment H (A.erase i) t at h
  have h2 : ((2 * Real.sqrt (t j.1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (hq _))
  rw [← mul_right_inj' h2, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [← hS]
  change (Real.sqrt (t i.1))⁻¹ • G.coordinate i.1 i.2 (vary j.2 (φ j.1)) = _
  rw [coordinate_vary, reduction]
  split
  · rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hq]
  · simp

end Reduction

section Momentum

variable {t : Fin m → ℝ}

/-- The star: every vertex but the last is joined to the last by one edge. -/
def star (m : ℕ) : Graph (m + 1) m where
  src := Fin.castSucc
  tgt _ := Fin.last m
  src_ne_tgt e := (Fin.castSucc_lt_last e).ne

theorem star_connected (m : ℕ) : (star m).Connected := by
  have h (v : Fin (m + 1)) : Relation.ReflTransGen (star m).Adj v (Fin.last m) ∧
      Relation.ReflTransGen (star m).Adj (Fin.last m) v := by
    refine Fin.lastCases ⟨.refl, .refl⟩ (fun e => ?_) v
    exact ⟨.single ⟨e, .inl ⟨rfl, rfl⟩⟩, .single ⟨e, .inr ⟨rfl, rfl⟩⟩⟩
  exact fun v w => (h v).1.trans (h w).2

theorem star_diff (x : Fin m → Space H T) (e : Fin m) : (star m).anchoredDiff x e = x e := by
  rw [anchoredDiff_apply]
  change anchorPos m H T x (Fin.castSucc e) - anchorPos m H T x (Fin.last m) = _
  rw [anchorPos_castSucc, anchorPos_last, sub_zero]

theorem star_along (φ : Fin m → ℝ) (e : Fin m) : (star m).along φ e = φ e := by
  have h (v : Fin m) : (star m).incidence e v = if v = e then 1 else 0 := by
    simp [incidence, star, Fin.castSucc_inj, (Fin.castSucc_lt_last v).ne', eq_comm]
  simp [along, h]

/-- The flow with the Gaussian variables `x` on the edges, projected by `R`. -/
def flow (R : Fin m → Fin m → ℝ) (x : Fin m → Space 0 T) (e : Fin m) (b : Fin T) : ℝ :=
  ∑ k, R e k * (x k).2 b

/-- The value which replaces the topological coordinate `s_e` in momentum variables. -/
def flowCoordinate (R : Fin m → Fin m → ℝ) (t : Fin m → ℝ) (x : Fin m → Space 0 T)
    (j : Fin m × Fin T) : ℂ :=
  Complex.I * ((Real.sqrt (t j.1) * flow R x j.1 j.2 : ℝ) : ℂ)

/-- The moments of the flow against the independent Gaussian weights. -/
def flowMoment (R : Fin m → Fin m → ℝ) (t : Fin m → ℝ) (A : Finset (Fin m × Fin T)) : ℂ :=
  ∫ x : Fin m → Space 0 T, (∏ j ∈ A, flowCoordinate R t x j) *
    (star m).anchoredWeight 0 0 ((x, t) : GraphSpace m m 0 T)

/-- The replacement as a linear function. -/
def flowLinear (R : Fin m → Fin m → ℝ) (t : Fin m → ℝ) (j : Fin m × Fin T) :
    (Fin m → Space 0 T) →L[ℝ] ℂ :=
  (Complex.I * (Real.sqrt (t j.1) : ℂ)) • ∑ k, R j.1 k • (star m).coordinate k j.2

theorem flowLinear_apply (R : Fin m → Fin m → ℝ) (t : Fin m → ℝ) (j : Fin m × Fin T)
    (x : Fin m → Space 0 T) : flowLinear R t j x = flowCoordinate R t x j := by
  simp [flowLinear, flowCoordinate, flow, coordinate_apply, star_diff, mul_assoc]

theorem integrable_flow (ht : ∀ e, 0 < t e) (R : Fin m → Fin m → ℝ)
    (A : Finset (Fin m × Fin T)) :
    Integrable (fun x : Fin m → Space 0 T => (∏ j ∈ A, flowCoordinate R t x j) *
      (star m).anchoredWeight 0 0 ((x, t) : GraphSpace m m 0 T)) volume := by
  simpa only [flowLinear_apply] using integrable_linear (star_connected m) ht (flowLinear R t) A

theorem flowMoment_reduce (ht : ∀ e, 0 < t e) {C R : Fin m → Fin m → ℝ}
    (hC : ∀ e i, e ≠ i → C e i = -(t e * t i * R i e))
    (hR : ∀ e i, ∑ k, R e k * (t k * R i k) = R e i)
    (A : Finset (Fin m × Fin T)) (j : Fin m × Fin T) (hj : j ∉ A) :
    flowMoment R t (insert j A) =
      ∑ i ∈ A, reduction C t j i * flowMoment R t (A.erase i) := by
  have hq (e : Fin m) : Real.sqrt (t e) ≠ 0 := (Real.sqrt_pos.mpr (ht e)).ne'
  have hq' : ((Real.sqrt (t j.1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq _)
  let u : Fin m → ℝ := fun k => t k * R j.1 k
  have h := Moment.recursion (μ := (volume : Measure (Fin m → Space 0 T)))
    (S := flowLinear R t) (differentiable_weight (star_connected m) ht)
    (integrable_linear (star_connected m) ht (flowLinear R t))
    (j := j) (v := vary j.2 u) (a := 2 * (Complex.I * (Real.sqrt (t j.1) : ℂ))⁻¹) (fun x => by
      rw [fderiv_weight (star_connected m) ht]
      simp only [star_along, star_diff]
      have hs : ∑ e, u e * (x e).2 j.2 / t e = flow R x j.1 j.2 :=
        Finset.sum_congr rfl fun e _ => by
          have := (ht e).ne'
          simp only [u]
          field_simp
      rw [hs, flowLinear_apply, flowCoordinate]
      push_cast
      field_simp) hj
  simp only [flowLinear_apply] at h
  change _ * flowMoment R t (insert j A) = ∑ i ∈ A, _ * flowMoment R t (A.erase i) at h
  have h2 : 2 * (Complex.I * (Real.sqrt (t j.1) : ℂ))⁻¹ ≠ 0 :=
    mul_ne_zero two_ne_zero (inv_ne_zero (mul_ne_zero Complex.I_ne_zero hq'))
  rw [← mul_right_inj' h2, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc]
  congr 1
  rw [flowCoordinate, reduction]
  have hf : flow R (vary (H := 0) j.2 u) i.1 i.2 = if i.2 = j.2 then R i.1 j.1 else 0 := by
    by_cases hb : i.2 = j.2
    · rw [ite_eq_left hb, ← hR]
      simp [flow, vary, hb, u]
    · simp [flow, vary, hb]
  rw [hf]
  by_cases hb : i.2 = j.2
  · have hne : j.1 ≠ i.1 := fun he => hj ((Prod.ext he hb.symm : j = i) ▸ hi)
    rw [ite_eq_left hb, ite_eq_left hb, hC _ _ hne]
    have hi' : ((Real.sqrt (t i.1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq _)
    have h₁ : ((t i.1 : ℝ) : ℂ) = (Real.sqrt (t i.1) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (ht _).le]
    have h₂ : ((t j.1 : ℝ) : ℂ) = (Real.sqrt (t j.1) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (ht _).le]
    push_cast
    rw [h₁, h₂]
    field_simp
    linear_combination ((R i.1 j.1 : ℝ) : ℂ) * Complex.I_sq
  · simp [hb]

theorem flowMoment_ne_zero (ht : ∀ e, 0 < t e) (R : Fin m → Fin m → ℝ) :
    flowMoment (T := T) R t ∅ ≠ 0 := by
  have hw (x : Fin m → Space 0 T) :
      (star m).anchoredWeight 0 0 ((x, t) : GraphSpace m m 0 T) =
        ((((Real.pi ^ (-(T : ℝ) / 2)) ^ m * Real.exp (-(star m).quad x t) : ℝ)) : ℂ) := by
    rw [anchoredWeight_eq, anchoredExponent_zero _ x ht]
    push_cast
    rfl
  have hi := integrable_flow (T := T) ht R ∅
  simp only [flowMoment, Finset.prod_empty, one_mul, hw] at hi ⊢
  rw [integral_complex_ofReal]
  refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
  rw [integral_const_mul]
  refine mul_pos (pow_pos (Real.rpow_pos_of_pos Real.pi_pos _) _) (integral_exp_pos ?_)
  have h := (hi.re.const_mul ((Real.pi ^ (-(T : ℝ) / 2)) ^ m)⁻¹)
  refine h.congr (.of_forall fun x => ?_)
  have h0 : (Real.pi ^ (-(T : ℝ) / 2)) ^ m ≠ 0 :=
    (pow_pos (Real.rpow_pos_of_pos Real.pi_pos _) _).ne'
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  field_simp

/-- **Moments in momentum variables.** The projection `R` onto the flows without sources turns
the moments of the topological coordinates into moments of flows. -/
theorem sMoment_flow {G : Graph (n + 1) m} (hG : G.Connected) (ht : ∀ e, 0 < t e) :
    ∃ R : Fin m → Fin m → ℝ, (∀ v i, ∑ e, G.incidence e v * R e i = 0) ∧
      ∀ A : Finset (Fin m × Fin T),
        G.sMoment H A t * flowMoment R t (∅ : Finset (Fin m × Fin T)) =
          flowMoment R t A * G.sMoment H (∅ : Finset (Fin m × Fin T)) t := by
  obtain ⟨φ, R, hφ, hC, hR, h0⟩ := G.exists_flow hG ht
  exact ⟨R, h0, Moment.unique (sMoment_reduce hG ht hφ) (flowMoment_reduce ht hC hR)⟩

end Momentum

end Graph
end HTProof

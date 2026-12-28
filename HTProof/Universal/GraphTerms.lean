module

public import HTProof.Universal.GraphGauss
public import HTProof.Universal.GraphTree
public import HTProof.Universal.GraphInsert

/-!
# The coefficients of `∂_z^q ω_Γ` as a finite sum of bounded terms

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

Here `q` is a word in the shifts and `∂_z^q ω_Γ` is `Graph.omegaD`: for the empty word it is
`ω_Γ(λ, z)`, and at `z = 0` it gives the coefficients of the formal series in the shifts.

* `Graph.coeff_omegaD_eq_sum`: a coefficient of `∂_z^q ω_Γ(λ, z)` at positive Schwinger times
  is the sum, over the sets `D` of slots which contribute their `dt`, of a constant, a monomial
  in the inverse times and the integral over the positions of a product of functions `y` and
  `s` along the edges against the weight.
* `Graph.exists_norm_coeff_omegaD_le`: its modulus is at most a sum over `D` of constants,
  which do not depend on the Schwinger times and vanish with the constant of `D`, times
  monomials in the square roots of the times.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The numerical factor of the coefficient of `dt` in the one-form of a slot. -/
noncomputable def slotNum (i : Slot m H T) (t : Fin m → ℝ) : ℂ :=
  match i.2 with
  | Sum.inl _ => -((t i.1 : ℝ) : ℂ)⁻¹
  | Sum.inr _ => -(2 * ((t i.1 : ℝ) : ℂ))⁻¹

/-- The function of a slot: `y^a` or `s^b` along its edge. -/
noncomputable def Graph.slotFun (G : Graph (n + 1) m) (i : Slot m H T)
    (p : GraphSpace n m H T) : ℂ :=
  match i.2 with
  | Sum.inl a => yCoord a (G.anchoredEdgeMap i.1 p)
  | Sum.inr b => sCoord b (G.anchoredEdgeMap i.1 p)

theorem Graph.slotCoeff_eq (G : Graph (n + 1) m) (i : Slot m H T) (p : GraphSpace n m H T) :
    G.slotCoeff i p = slotNum i p.2 * G.slotFun i p := by
  obtain ⟨e, c⟩ := i
  cases c with
  | inl a =>
    simp only [Graph.slotCoeff, slotNum, Graph.slotFun]
    ring
  | inr b =>
    simp only [Graph.slotCoeff, slotNum, Graph.slotFun]
    ring

/-- The holomorphic slots of a set of slots. -/
def holPart (D : Finset (Slot m H T)) : Finset (Fin m × Fin H) :=
  Finset.univ.filter fun j => ((j.1, Sum.inl j.2) : Slot m H T) ∈ D

/-- The topological slots of a set of slots. -/
def realPart (D : Finset (Slot m H T)) : Finset (Fin m × Fin T) :=
  Finset.univ.filter fun j => ((j.1, Sum.inr j.2) : Slot m H T) ∈ D

/-- A product over a set of slots, split into the holomorphic and the topological slots. -/
theorem prod_slot_eq {M : Type*} [CommMonoid M] (D : Finset (Slot m H T))
    (g : Slot m H T → M) :
    ∏ i ∈ D, g i = (∏ j ∈ holPart D, g (j.1, Sum.inl j.2))
      * ∏ j ∈ realPart D, g (j.1, Sum.inr j.2) := by
  classical
  have h : ∏ i ∈ D, g i = ∏ i : Slot m H T, if i ∈ D then g i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h, holPart, realPart, Finset.prod_filter, Finset.prod_filter, Fintype.prod_prod_type,
    Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_sum_type]

/-- **A coefficient of `∂_z^q ω_Γ` as a sum over the slots which carry a `dt`.** -/
theorem Graph.coeff_omegaD_eq_sum (G : Graph (n + 1) m) (hG : G.Connected)
    (K : Finset (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Grassmann.coeff K (G.omegaD T lam z q t)
      = ∑ D : Finset (Slot m H T),
          (G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D
            * ∏ i, if i ∈ D then slotNum i t else slotScale i t)
          * ∫ x : Fin n → Space H T,
              (∏ j ∈ holPart D,
                  yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
                * (∏ j ∈ realPart D,
                  sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
                * G.zFactor q (x, t) * G.anchoredWeight lam z (x, t) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ,
      l = Grassmann.coeff K ∘ₗ fibreMap n m H T := ⟨_, rfl⟩
  have hcoeff : Grassmann.coeff K (G.omegaD T lam z q t)
      = ∫ x : Fin n → Space H T, G.zFactor q (x, t) * l (G.anchoredForm lam z (x, t)) := by
    rw [G.coeff_omegaD, hl]
  have hpoint : ∀ x : Fin n → Space H T, l (G.anchoredForm lam z (x, t))
      = ∑ D : Finset (Slot m H T),
          (G.slotConst l D * ∏ i, if i ∈ D then slotNum i t else slotScale i t)
          * ((∏ j ∈ holPart D,
                yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * (∏ j ∈ realPart D,
                sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * G.anchoredWeight lam z (x, t)) := by
    intro x
    have hw : planeWave lam ((x, t) : GraphSpace n m H T)
        * ((List.finRange m).map fun e =>
            weightAt (z e) (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))).prod
        = G.anchoredWeight lam z (x, t) := by
      rw [Graph.anchoredWeight, Fin.prod_univ_def]
    rw [G.anchoredForm_apply lam z (p := (x, t)) ht, hw,
      G.vecs_eq_map_slotVec (p := (x, t)) ht, List.map_map, map_smul, smul_eq_mul]
    have h := G.apply_prod_slotVec l ((x, t) : GraphSpace n m H T)
    rw [show ((ExteriorAlgebra.ι ℂ : (GraphDir n m H T → ℂ) →ₗ[ℂ] _) ∘ fun i : Slot m H T =>
        G.slotVec i ((x, t) : GraphSpace n m H T))
      = fun i => ExteriorAlgebra.ι ℂ (G.slotVec i ((x, t) : GraphSpace n m H T)) from rfl, h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hprod : (∏ i, if i ∈ D then G.slotCoeff i ((x, t) : GraphSpace n m H T)
          else slotScale i t)
        = (∏ i, if i ∈ D then slotNum i t else slotScale i t)
          * ∏ i ∈ D, G.slotFun i ((x, t) : GraphSpace n m H T) := by
      have h1 : ∏ i ∈ D, G.slotFun i ((x, t) : GraphSpace n m H T)
          = ∏ i : Slot m H T, if i ∈ D then G.slotFun i ((x, t) : GraphSpace n m H T)
            else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ D
      · simp only [hi, ↓reduceIte, G.slotCoeff_eq]
      · simp only [hi, ↓reduceIte, mul_one]
    have hsplit : ∏ i ∈ D, G.slotFun i ((x, t) : GraphSpace n m H T)
        = (∏ j ∈ holPart D,
            yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
          * ∏ j ∈ realPart D,
            sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)) :=
      prod_slot_eq D fun i => G.slotFun i ((x, t) : GraphSpace n m H T)
    change G.anchoredWeight lam z (x, t)
        * ((∏ i, if i ∈ D then G.slotCoeff i ((x, t) : GraphSpace n m H T)
            else slotScale i t) * G.slotConst l D) = _
    rw [hprod, hsplit]
    ring
  have hint : ∀ D ∈ (Finset.univ : Finset (Finset (Slot m H T))),
      Integrable (fun x : Fin n → Space H T => G.zFactor q (x, t)
        * ((G.slotConst l D * ∏ i, if i ∈ D then slotNum i t else slotScale i t)
          * ((∏ j ∈ holPart D,
                yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * (∏ j ∈ realPart D,
                sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * G.anchoredWeight lam z (x, t)))) volume := by
    intro D _
    have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG lam z).mul_poly1
      (((Poly1.finset_prod (holPart D) (fun j p => yCoord j.2 (G.anchoredEdgeMap j.1 p))
          fun j _ => (poly2_yCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1).mul
        (Poly1.finset_prod (realPart D) (fun j p => sCoord j.2 (G.anchoredEdgeMap j.1 p))
          fun j _ => (poly2_sCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1)).mul
        (G.poly1_zFactor q))
    have hi := (h.integrable_fibre (μ := volume) ht).const_mul
      (G.slotConst l D * ∏ i, if i ∈ D then slotNum i t else slotScale i t)
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [hcoeff]
  simp only [hpoint, Finset.mul_sum]
  rw [integral_finsetSum _ hint, ← hl]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- A power of `√q` times `exp(-q)` is at most a constant times `exp(-q / 2)`. -/
theorem sqrt_pow_mul_exp_neg_le {q : ℝ} (hq : 0 ≤ q) (r : ℕ) :
    Real.sqrt q ^ r * Real.exp (-q)
      ≤ (r.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-q / 2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt q := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ Real.sqrt_nonneg q
  have hq' : q = u ^ 2 := by rw [hu, Real.sq_sqrt hq]
  rw [← hu, hq']
  have h1 : u ^ r ≤ r.factorial * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u hu0 r
    have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
    rw [div_le_iff₀ hf] at h
    linarith
  have h2 : Real.exp u * Real.exp (-u ^ 2) ≤ Real.exp (1 / 2) * Real.exp (-u ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (u - 1)]
  calc u ^ r * Real.exp (-u ^ 2)
      ≤ (r.factorial * Real.exp u) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = r.factorial * (Real.exp u * Real.exp (-u ^ 2)) := by ring
    _ ≤ r.factorial * (Real.exp (1 / 2) * Real.exp (-u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = (r.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-u ^ 2 / 2) := by ring

/-- **A coefficient of `∂_z^q ω_Γ` is bounded by monomials in the square roots of the
times.** For a connected graph there are constants `A D ≥ 0`, one for each set `D` of slots,
which depend on the graph, the momenta, the shifts and the word `q` but not on the Schwinger
times, and which vanish when the constant of `D` vanishes, such that at all positive times the
modulus of the coefficient is at most the sum over `D` of `A D` times the monomial of `D`: the
product of the moduli of the numerical factors of the slots, times `√t_k ^ (2 H + T)` for the
edges of the greedy spanning tree. Each function `y` of the word is replaced by a Kirchhoff
current, which is bounded by the momenta. -/
theorem Graph.exists_norm_coeff_omegaD_le (G : Graph (n + 1) m) (hG : G.Connected)
    (K : Finset (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) :
    ∃ A : Finset (Slot m H T) → ℝ, (∀ D, 0 ≤ A D)
      ∧ (∀ D, G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D = 0 → A D = 0)
      ∧ ∀ t : Fin m → ℝ, (∀ e, 0 < t e) →
        ‖Grassmann.coeff K (G.omegaD T lam z q t)‖
          ≤ ∑ D : Finset (Slot m H T), A D
              * ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
                * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := G.exists_integral_exp_quad_le (H := H) (T := T) hG
  obtain ⟨Cz, hCz⟩ : ∃ Cz : ℝ,
      Cz = Real.exp (∑ e, ∑ a, ‖z e a‖ * (4 * ∑ v, ‖lam v a‖)) := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by
    rw [hCz]
    exact (Real.exp_pos _).le
  obtain ⟨cπ, hcπ⟩ : ∃ cπ : ℝ, cπ = (Real.pi ^ (-(T : ℝ) / 2)) ^ m := ⟨_, rfl⟩
  have hcπ0 : 0 ≤ cπ := by
    rw [hcπ]
    exact pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) _
  obtain ⟨Cq, hCq⟩ : ∃ Cq : ℝ, Cq = ∏ i, 4 * ∑ v, ‖lam v (q i).2‖ := ⟨_, rfl⟩
  have hCq0 : 0 ≤ Cq := by
    rw [hCq]
    exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => norm_nonneg _)
  have hlam0 : ∀ D : Finset (Slot m H T), 0 ≤ ∏ j ∈ holPart D, 4 * ∑ v, ‖lam v j.2‖ :=
    fun D => Finset.prod_nonneg fun j _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => norm_nonneg _)
  refine ⟨fun D => ‖G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D‖
      * (Cz * ((∏ j ∈ holPart D, 4 * ∑ v, ‖lam v j.2‖) * Cq)
        * (cπ * ((realPart D).card.factorial * Real.exp (1 / 2)) * C)), ?_, ?_, ?_⟩
  · intro D
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hCz0 (mul_nonneg (hlam0 D) hCq0))
      (mul_nonneg (mul_nonneg hcπ0 (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)) hC0))
  · intro D hD
    simp only [hD, norm_zero, zero_mul]
  · intro t ht
    obtain ⟨x₀, hx₀, hk⟩ := G.exists_kirchhoff (T := T) hG lam ht
    rw [G.coeff_omegaD_eq_sum hG K lam z q ht]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => ?_)
    -- the localization
    obtain ⟨P, hP⟩ : ∃ P : GraphSpace n m H T → ℂ, P = fun p =>
        ∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 p) := ⟨_, rfl⟩
    have hP1 : Poly1 (posTimes m) P := by
      rw [hP]
      exact Poly1.finset_prod (realPart D) (fun j p => sCoord j.2 (G.anchoredEdgeMap j.1 p))
        fun j _ => (poly2_sCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1
    have hP2 : ∀ (ζ : ℂ) (p : GraphSpace n m H T), P (rotG ζ p) = P p := by
      intro ζ p
      rw [hP]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : G.anchoredEdgeMap j.1 (rotG ζ p) = rotST ζ (G.anchoredEdgeMap j.1 p) :=
        DFunLike.congr_fun (G.anchoredEdgeMap_comp_rotG j.1 ζ) p
      rw [h1, sCoord_rotST]
    have hP3 : ∀ (x x' : Fin n → Space H T) (t' : Fin m → ℝ), (∀ v, (x' v).2 = 0) →
        P (x + x', t') = P (x, t') := by
      intro x x' t' hx'
      rw [hP]
      exact Finset.prod_congr rfl fun j _ => G.sCoord_anchored_add j.1 j.2 x x' t' hx'
    -- the functions `y` of the slots of `D` and of the word, as one family
    obtain ⟨S', hS'⟩ : ∃ S' : Finset ((Fin m × Fin H) ⊕ Fin k),
        S' = (holPart D).disjSum Finset.univ := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : (Fin m × Fin H) ⊕ Fin k → Fin m × Fin H, f = Sum.elim id q :=
      ⟨_, rfl⟩
    have hprodS : ∀ p : GraphSpace n m H T,
        ∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1 p)
          = (∏ j ∈ holPart D, yCoord j.2 (G.anchoredEdgeMap j.1 p))
            * ∏ i : Fin k, yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := by
      intro p
      rw [hS', hf, Finset.prod_disjSum]
      rfl
    have hzF : ∀ p : GraphSpace n m H T, G.zFactor q p
        = (-1) ^ k * ∏ i : Fin k, yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := by
      intro p
      rw [Graph.zFactor, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hloc := G.integral_localize hG lam z ht x₀ hx₀ hk S' f P hP1 hP2 hP3
    have hPx : ∀ x : Fin n → Space H T, P (x, t)
        = ∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)) :=
      fun x => by rw [hP]
    have hrew : ∫ x : Fin n → Space H T,
          (∏ j ∈ holPart D, yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
            * (∏ j ∈ realPart D,
              sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
            * G.zFactor q (x, t) * G.anchoredWeight lam z (x, t)
        = (-1) ^ k * (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
          * (∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1
              ((x₀, t) : GraphSpace n m H T)))
          * ∫ x : Fin n → Space H T, P (x, t) * G.anchoredWeight 0 0 (x, t)) := by
      rw [← hloc, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hprodS, hzF, hPx]
      ring
    simp only [hPx] at hrew
    rw [hrew]
    -- the three factors
    have hexp : ‖exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))‖ ≤ Cz := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [hCz, norm_neg]
      refine Real.exp_le_exp.mpr ?_
      rw [Graph.zDot]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (G.norm_yCoord_le_of_kirchhoff lam ht x₀ hk e a)
        (norm_nonneg _)
    have hy : ‖∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1
          ((x₀, t) : GraphSpace n m H T))‖
        ≤ (∏ j ∈ holPart D, 4 * ∑ v, ‖lam v j.2‖) * Cq := by
      rw [hprodS, norm_mul, norm_prod, norm_prod, hCq]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
          fun j _ => G.norm_yCoord_le_of_kirchhoff lam ht x₀ hk j.1 j.2)
        (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          fun i _ => G.norm_yCoord_le_of_kirchhoff lam ht x₀ hk (q i).1 (q i).2)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hlam0 D)
    have hpoint : ∀ x : Fin n → Space H T,
        ‖(∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
            * G.anchoredWeight 0 0 (x, t)‖
          ≤ cπ * ((realPart D).card.factorial * Real.exp (1 / 2))
            * Real.exp (-(G.quad x t) / 2) := by
      intro x
      have hq : 0 ≤ G.quad x t := G.quad_nonneg x ht
      have hs : ‖∏ j ∈ realPart D,
            sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T))‖
          ≤ Real.sqrt (G.quad x t) ^ (realPart D).card := by
        rw [norm_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
          fun j _ => G.norm_sCoord_le_sqrt_quad j.1 j.2 x ht
      rw [norm_mul, G.norm_anchoredWeight_zero x ht, ← hcπ]
      calc ‖∏ j ∈ realPart D,
              sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T))‖
            * (cπ * Real.exp (-G.quad x t))
          ≤ Real.sqrt (G.quad x t) ^ (realPart D).card * (cπ * Real.exp (-G.quad x t)) :=
            mul_le_mul_of_nonneg_right hs (mul_nonneg hcπ0 (Real.exp_pos _).le)
        _ = cπ * (Real.sqrt (G.quad x t) ^ (realPart D).card * Real.exp (-G.quad x t)) := by
            ring
        _ ≤ cπ * (((realPart D).card.factorial : ℝ) * Real.exp (1 / 2)
              * Real.exp (-(G.quad x t) / 2)) :=
            mul_le_mul_of_nonneg_left (sqrt_pow_mul_exp_neg_le hq _) hcπ0
        _ = cπ * ((realPart D).card.factorial * Real.exp (1 / 2))
              * Real.exp (-(G.quad x t) / 2) := by ring
    have hI : ‖∫ x : Fin n → Space H T,
          (∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
            * G.anchoredWeight 0 0 (x, t)‖
        ≤ cπ * ((realPart D).card.factorial * Real.exp (1 / 2))
          * (C * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)) := by
      have h1 := norm_integral_le_of_norm_le (μ := volume)
        (((hC t ht).1).const_mul (cπ * ((realPart D).card.factorial * Real.exp (1 / 2))))
        (Filter.Eventually.of_forall hpoint)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hC t ht).2
        (mul_nonneg hcπ0 (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)))
    have hnum : ‖∏ i : Slot m H T, if i ∈ D then slotNum i t else slotScale i t‖
        = ∏ i : Slot m H T, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖ := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    have hnum0 : 0 ≤ ∏ i : Slot m H T, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖ :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> exact norm_nonneg _
    have h3 : ‖exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))‖
          * ‖∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1
            ((x₀, t) : GraphSpace n m H T))‖
          * ‖∫ x : Fin n → Space H T,
            (∏ j ∈ realPart D,
                sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * G.anchoredWeight 0 0 (x, t)‖
        ≤ Cz * ((∏ j ∈ holPart D, 4 * ∑ v, ‖lam v j.2‖) * Cq)
          * (cπ * ((realPart D).card.factorial * Real.exp (1 / 2))
            * (C * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T))) :=
      mul_le_mul (mul_le_mul hexp hy (norm_nonneg _) hCz0) hI (norm_nonneg _)
        (mul_nonneg hCz0 (mul_nonneg (hlam0 D) hCq0))
    have hsign : ‖((-1 : ℂ)) ^ k‖ = 1 := by
      rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hnum, hsign, one_mul]
    calc ‖G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D‖
          * (∏ i : Slot m H T, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * (‖exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))‖
            * ‖∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1
              ((x₀, t) : GraphSpace n m H T))‖
            * ‖∫ x : Fin n → Space H T,
              (∏ j ∈ realPart D,
                  sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
                * G.anchoredWeight 0 0 (x, t)‖)
        ≤ ‖G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D‖
          * (∏ i : Slot m H T, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * (Cz * ((∏ j ∈ holPart D, 4 * ∑ v, ‖lam v j.2‖) * Cq)
            * (cπ * ((realPart D).card.factorial * Real.exp (1 / 2))
              * (C * ∏ k ∈ G.tree, Real.sqrt (t k) ^ (2 * H + T)))) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg _) hnum0)
      _ = _ := by ring

/-- **A coefficient of `∂_z^q ω_Γ(λ, z)` at a solution of Kirchhoff's equations.** Let `x₀`
solve Kirchhoff's equations for the momenta `λ` at the times `t`, with currents `ŷ`. Then the
coefficient is `exp(-z · ŷ) ∏_i (-ŷ_(q i))` times a sum over the sets `D` of slots which does
not depend on the shifts or on the word. -/
theorem Graph.coeff_omegaD_localized (G : Graph (n + 1) m) (hG : G.Connected)
    (K : Finset (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (x₀ : Fin n → Space H T) (hx₀ : ∀ v, (x₀ v).2 = 0)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a) :
    Grassmann.coeff K (G.omegaD T lam z q t)
      = (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
          * G.zFactor q ((x₀, t) : GraphSpace n m H T))
        * ∑ D : Finset (Slot m H T),
          (G.slotConst (Grassmann.coeff K ∘ₗ fibreMap n m H T) D
            * ∏ i, if i ∈ D then slotNum i t else slotScale i t)
          * ((∏ j ∈ holPart D,
              yCoord j.2 (G.anchoredEdgeMap j.1 ((x₀, t) : GraphSpace n m H T)))
            * ∫ x : Fin n → Space H T,
              (∏ j ∈ realPart D,
                  sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
                * G.anchoredWeight 0 0 (x, t)) := by
  classical
  rw [G.coeff_omegaD_eq_sum hG K lam z q ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  obtain ⟨P, hP⟩ : ∃ P : GraphSpace n m H T → ℂ, P = fun p =>
      ∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 p) := ⟨_, rfl⟩
  have hP1 : Poly1 (posTimes m) P := by
    rw [hP]
    exact Poly1.finset_prod (realPart D) (fun j p => sCoord j.2 (G.anchoredEdgeMap j.1 p))
      fun j _ => (poly2_sCoord (G.anchoredEdgeMap j.1) j.1 (fun _ => rfl) j.2).1
  have hP2 : ∀ (ζ : ℂ) (p : GraphSpace n m H T), P (rotG ζ p) = P p := by
    intro ζ p
    rw [hP]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : G.anchoredEdgeMap j.1 (rotG ζ p) = rotST ζ (G.anchoredEdgeMap j.1 p) :=
      DFunLike.congr_fun (G.anchoredEdgeMap_comp_rotG j.1 ζ) p
    rw [h1, sCoord_rotST]
  have hP3 : ∀ (x x' : Fin n → Space H T) (t' : Fin m → ℝ), (∀ v, (x' v).2 = 0) →
      P (x + x', t') = P (x, t') := by
    intro x x' t' hx'
    rw [hP]
    exact Finset.prod_congr rfl fun j _ => G.sCoord_anchored_add j.1 j.2 x x' t' hx'
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ((Fin m × Fin H) ⊕ Fin k),
      S' = (holPart D).disjSum Finset.univ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (Fin m × Fin H) ⊕ Fin k → Fin m × Fin H, f = Sum.elim id q :=
    ⟨_, rfl⟩
  have hprodS : ∀ p : GraphSpace n m H T,
      ∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1 p)
        = (∏ j ∈ holPart D, yCoord j.2 (G.anchoredEdgeMap j.1 p))
          * ∏ i : Fin k, yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := by
    intro p
    rw [hS', hf, Finset.prod_disjSum]
    rfl
  have hzF : ∀ p : GraphSpace n m H T, G.zFactor q p
      = (-1) ^ k * ∏ i : Fin k, yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := by
    intro p
    rw [Graph.zFactor, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hloc := G.integral_localize hG lam z ht x₀ hx₀ hk S' f P hP1 hP2 hP3
  have hPx : ∀ x : Fin n → Space H T, P (x, t)
      = ∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)) :=
    fun x => by rw [hP]
  have hrew : ∫ x : Fin n → Space H T,
        (∏ j ∈ holPart D, yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
          * (∏ j ∈ realPart D,
            sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
          * G.zFactor q (x, t) * G.anchoredWeight lam z (x, t)
      = (-1) ^ k * (exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
        * (∏ i ∈ S', yCoord (f i).2 (G.anchoredEdgeMap (f i).1
            ((x₀, t) : GraphSpace n m H T)))
        * ∫ x : Fin n → Space H T, P (x, t) * G.anchoredWeight 0 0 (x, t)) := by
    rw [← hloc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hprodS, hzF, hPx]
    ring
  simp only [hPx] at hrew
  rw [hrew, hprodS, hzF]
  ring

/-- **At fixed Schwinger times the shifts act through the Kirchhoff currents.** Let `x₀` solve
Kirchhoff's equations for the momenta `λ` at the times `t`, with currents `ŷ`. Then
`∂_z^q ω_Γ(λ, z) = exp(-z · ŷ) ∏_i (-ŷ_(q i)) ω_Γ(λ, 0)`, coefficient by coefficient. -/
theorem Graph.coeff_omegaD_eq_mul (G : Graph (n + 1) m) (hG : G.Connected)
    (K : Finset (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (x₀ : Fin n → Space H T) (hx₀ : ∀ v, (x₀ v).2 = 0)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a) :
    Grassmann.coeff K (G.omegaD T lam z q t)
      = exp (-G.zDot z ((x₀, t) : GraphSpace n m H T))
        * G.zFactor q ((x₀, t) : GraphSpace n m H T)
        * Grassmann.coeff K (G.omega T lam 0 t) := by
  have h1 := G.coeff_omegaD_localized (T := T) hG K lam z q ht x₀ hx₀ hk
  have h0 := G.coeff_omegaD_localized (T := T) hG K lam 0 (Fin.elim0 : Fin 0 → Fin m × Fin H)
    ht x₀ hx₀ hk
  have hz0 : G.zDot (0 : Fin m → Fin H → ℂ) ((x₀, t) : GraphSpace n m H T) = 0 := by
    simp [Graph.zDot]
  have hq0 : G.zFactor (Fin.elim0 : Fin 0 → Fin m × Fin H) ((x₀, t) : GraphSpace n m H T)
      = 1 := by
    simp [Graph.zFactor]
  rw [G.omegaD_nil, hz0, hq0, neg_zero, Complex.exp_zero, one_mul, one_mul] at h0
  rw [h1, h0]

end HTProof

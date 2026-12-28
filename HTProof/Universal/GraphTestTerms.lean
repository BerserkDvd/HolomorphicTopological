module

public import HTProof.Universal.GraphEnvelope
public import HTProof.Universal.GraphTerms
public import HTProof.Universal.GraphTest
public import HTProof.Universal.UniformMoment

/-!
# The integral of test data over the positions, term by term

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

The graph has its last vertex at the origin. The test form `a` is a form on the other
positions; a graph of `SPEC.md` with test data on all its vertices is the case in which the
last vertex is isolated. `Graph.wA` is the integral over the positions of `a` times the
propagators at zero shift, with a word of functions `-y_e^a` inserted: a coefficient of
`w_Γ[a](z)` in the shifts.

* `Graph.apply_anchoredForm_eq_sum`: a linear functional of the graph integrand as a sum over
  the sets of slots which carry a `dt`.
* `Graph.integral_envelope_sProd_le`: the integral of a Gaussian envelope along auxiliary edges
  against functions `s` and the Gaussian weight is at most a constant times the product, over
  the greedy tree of the graph with the auxiliary edges, of `√t ^ (2 H + T)`.
* `Graph.exists_norm_coeff_wA_le`: if the coefficients of `a` have such an envelope, each
  coefficient of `Graph.wA` is bounded, uniformly in the Schwinger times, by a sum over the
  coefficients `I` of `a` and the sets `D` of slots of constants times explicit monomials in the
  Schwinger times. The constant of `(I, D)` vanishes with `Graph.slotConst` of the functional
  `testFunctional K I`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- **A linear functional of the graph integrand as a sum over the slots which carry a
`dt`.** -/
theorem Graph.apply_anchoredForm_eq_sum (G : Graph (n + 1) m)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (x : Fin n → Space H T) :
    l (G.anchoredForm lam z (x, t))
      = ∑ D : Finset (Slot m H T),
          (G.slotConst l D * ∏ i, if i ∈ D then slotNum i t else slotScale i t)
          * ((∏ j ∈ holPart D,
                yCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * (∏ j ∈ realPart D,
                sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n m H T)))
              * G.anchoredWeight lam z (x, t)) := by
  classical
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

/-- **The Gaussian integral with an envelope along auxiliary edges.** If the graph together
with the auxiliary graph is connected, the integral of the envelope against `r` functions `s`
and the Gaussian weight is at most a constant times the product, over the greedy tree of the
graph with the auxiliary edges, of `√t ^ (2 H + T)`. -/
theorem Graph.integral_envelope_sProd_le (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Fin m → ℝ), (∀ e, 0 < t e) → ∀ R : Finset (Fin m × Fin T),
      ∫ x : Fin n → Space H T, Real.exp (-A.quad x τ)
          * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖)
        ≤ C * ((R.card.factorial : ℝ) * ∏ k' ∈ (G.append A).tree,
          Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) := by
  obtain ⟨C, hC0, hC⟩ := (G.append A).exists_integral_exp_quad_le (H := H) (T := T) hGA
  obtain ⟨cπ, hcπ⟩ : ∃ cπ : ℝ, cπ = (Real.pi ^ (-(T : ℝ) / 2)) ^ m := ⟨_, rfl⟩
  have hcπ0 : 0 ≤ cπ := hcπ ▸ pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) m
  refine ⟨cπ * Real.exp (1 / 2) * C,
    mul_nonneg (mul_nonneg hcπ0 (Real.exp_pos _).le) hC0, fun t ht R => ?_⟩
  have htt : ∀ e, 0 < Fin.append t τ e := by
    intro e
    refine Fin.addCases (fun i => ?_) (fun j => ?_) e
    · rw [Fin.append_left]
      exact ht i
    · rw [Fin.append_right]
      exact hτ j
  obtain ⟨hint, hle⟩ := hC (Fin.append t τ) htt
  have hpoint : ∀ x : Fin n → Space H T, Real.exp (-A.quad x τ)
        * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖)
      ≤ cπ * ((R.card.factorial : ℝ) * Real.exp (1 / 2))
        * Real.exp (-((G.append A).quad x (Fin.append t τ)) / 2) := by
    intro x
    have hq : 0 ≤ G.quad x t := G.quad_nonneg x ht
    have hqA : 0 ≤ A.quad x τ := A.quad_nonneg x hτ
    have hs : ‖G.sProd R ((x, t) : GraphSpace n m H T)‖ ≤ Real.sqrt (G.quad x t) ^ R.card := by
      rw [Graph.sProd, norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
        fun j _ => G.norm_sCoord_le_sqrt_quad j.1 j.2 x ht
    have h1 : Real.sqrt (G.quad x t) ^ R.card * Real.exp (-G.quad x t)
        ≤ (R.card.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-(G.quad x t) / 2) :=
      sqrt_pow_mul_exp_neg_le hq _
    have h2 : Real.exp (-A.quad x τ) ≤ Real.exp (-(A.quad x τ) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(A.quad x τ) / 2) * Real.exp (-(G.quad x t) / 2)
        = Real.exp (-((G.append A).quad x (Fin.append t τ)) / 2) := by
      rw [← Real.exp_add, G.quad_append A x t τ]
      congr 1
      ring
    rw [G.norm_anchoredWeight_zero x ht, ← hcπ, ← h3]
    have hfac : 0 ≤ (R.card.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-(G.quad x t) / 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
    calc Real.exp (-A.quad x τ)
          * (‖G.sProd R ((x, t) : GraphSpace n m H T)‖ * (cπ * Real.exp (-G.quad x t)))
        ≤ Real.exp (-A.quad x τ)
          * (Real.sqrt (G.quad x t) ^ R.card * (cπ * Real.exp (-G.quad x t))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs (mul_nonneg hcπ0 (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ = cπ * Real.exp (-A.quad x τ)
          * (Real.sqrt (G.quad x t) ^ R.card * Real.exp (-G.quad x t)) := by ring
      _ ≤ cπ * Real.exp (-A.quad x τ)
          * ((R.card.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-(G.quad x t) / 2)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hcπ0 (Real.exp_pos _).le)
      _ ≤ cπ * Real.exp (-(A.quad x τ) / 2)
          * ((R.card.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-(G.quad x t) / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcπ0) hfac
      _ = cπ * ((R.card.factorial : ℝ) * Real.exp (1 / 2))
          * (Real.exp (-(A.quad x τ) / 2) * Real.exp (-(G.quad x t) / 2)) := by ring
  have hgauss := G.gaussEnv_append (H := H) (T := T) A hGA ht hτ
  have hcontA : Continuous fun x : Fin n → Space H T => Real.exp (-A.quad x τ) :=
    Real.continuous_exp.comp (A.continuous_quad τ).neg
  have hInt := hgauss.integrable_mul (fun x => (Real.exp_pos _).le) hcontA ht R
  calc ∫ x : Fin n → Space H T, Real.exp (-A.quad x τ)
          * (‖G.sProd R (x, t)‖ * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖)
      ≤ ∫ x : Fin n → Space H T, cπ * ((R.card.factorial : ℝ) * Real.exp (1 / 2))
          * Real.exp (-((G.append A).quad x (Fin.append t τ)) / 2) :=
        integral_mono hInt (hint.const_mul _) hpoint
    _ = cπ * ((R.card.factorial : ℝ) * Real.exp (1 / 2))
        * ∫ x : Fin n → Space H T, Real.exp (-((G.append A).quad x (Fin.append t τ)) / 2) :=
        integral_const_mul _ _
    _ ≤ cπ * ((R.card.factorial : ℝ) * Real.exp (1 / 2))
        * (C * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) :=
        mul_le_mul_of_nonneg_left hle
          (mul_nonneg hcπ0 (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
    _ = cπ * Real.exp (1 / 2) * C * ((R.card.factorial : ℝ)
        * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) := by ring

/-- The integral over the positions of a test form on the free positions times the propagators
of the graph at zero shift, with the word `q` of functions `-y_e^a` inserted. -/
noncomputable def Graph.wA (G : Graph (n + 1) m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) : Form (Fin m → ℝ) (Fin m) :=
  fibreIntegral (fun p => G.zFactor q p • (posEmbed (a p.1) * G.anchoredForm 0 0 p))

/-- The functional which gives the coefficient of `dt_K` after integration over the position
differentials, for the coefficient `I` of the test form. -/
noncomputable def testFunctional (K : Finset (Fin m)) (I : Finset (PosDir n H T)) :
    Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ :=
  (Grassmann.coeff K ∘ₗ fibreMap n m H T)
    ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial I))

theorem Graph.coeff_wA (G : Graph (n + 1) m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (q : Fin k → Fin m × Fin H) (t : Fin m → ℝ) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.wA a q t)
      = ∫ x : Fin n → Space H T, G.zFactor q (x, t)
          * ∑ I, Form.coeff I a x * testFunctional K I (G.anchoredForm 0 0 (x, t)) := by
  have happ : G.wA a q t = Grassmann.integral volume fun x : Fin n → Space H T =>
      G.zFactor q (x, t) • fibreMap n m H T (posEmbed (a x) * G.anchoredForm 0 0 (x, t)) := by
    rw [Graph.wA, fibreIntegral_eq_fibre]
    simp only [Form.fibre, map_smul]
  rw [happ, Grassmann.coeff_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul]
  congr 1
  have hsum : (posEmbed (a x) : Grassmann (GraphDir n m H T))
      = ∑ I, Form.coeff I a x • posEmbed (Grassmann.monomial I) := by
    conv_lhs => rw [Form.eq_sum_coeff a x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun I _ => map_smul _ _ _
  rw [hsum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul]
  rfl

/-- The numerical factor of the ordered product indexed by `D`. -/
noncomputable def slotWeight (D : Finset (Slot m H T)) (t : Fin m → ℝ) : ℂ :=
  ∏ i, if i ∈ D then slotNum i t else slotScale i t

/-- The indices of all holomorphic factors of a term, including the shift word. -/
def yLabels (D : Finset (Slot m H T)) (k : ℕ) : Finset ((Fin m × Fin H) ⊕ Fin k) :=
  (holPart D).disjSum Finset.univ

/-- Exact expansion before the estimates. Each shift contributes one minus sign. -/
theorem Graph.coeff_wA_eq_sum (G : Graph (n + 1) m)
    {a : Form (Fin n → Space H T) (PosDir n H T)} (K : Finset (Fin m))
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (hf : ∀ I, G.Tame t (Form.coeff I a)) :
    Grassmann.coeff K (G.wA a q t) =
      ∑ I, ∑ D : Finset (Slot m H T),
        (-1) ^ k * (G.slotConst (testFunctional K I) D * slotWeight D t) *
          ∫ x : Fin n → Space H T, Form.coeff I a x *
            (G.ysProd (yLabels D k) (Sum.elim id q) (realPart D) (x, t) *
              G.anchoredWeight 0 0 (x, t)) := by
  classical
  let Sy := fun D : Finset (Slot m H T) => yLabels D k
  let fy := Sum.elim (id : Fin m × Fin H → _) q
  let c := fun I (D : Finset (Slot m H T)) =>
    (-1) ^ k * (G.slotConst (testFunctional K I) D * slotWeight D t)
  -- the products of functions `y`
  have hys : ∀ (D : Finset (Slot m H T)) (p : GraphSpace n m H T),
      G.ysProd (Sy D) fy (realPart D) p
        = ((∏ j ∈ holPart D, yCoord j.2 (G.anchoredEdgeMap j.1 p))
            * ∏ i : Fin k, yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p))
          * ∏ j ∈ realPart D, sCoord j.2 (G.anchoredEdgeMap j.1 p) := by
    intro D p
    unfold Sy fy yLabels
    rw [Graph.ysProd, Finset.prod_disjSum]
    rfl
  have hzF : ∀ p : GraphSpace n m H T, G.zFactor q p
      = (-1) ^ k * ∏ i : Fin k, yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p) := by
    intro p
    rw [Graph.zFactor, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ I D, Integrable (fun x : Fin n → Space H T =>
      c I D * (Form.coeff I a x * (G.ysProd (Sy D) fy (realPart D) (x, t)
        * G.anchoredWeight 0 0 (x, t)))) volume := fun I D =>
    ((hf I).integrable_mul_ysProd ht (Sy D) fy (realPart D)).const_mul _
  change Grassmann.coeff K (G.wA a q t)
      = ∑ I, ∑ D : Finset (Slot m H T), c I D * ∫ x : Fin n → Space H T,
          Form.coeff I a x * (G.ysProd (Sy D) fy (realPart D) (x, t)
            * G.anchoredWeight 0 0 (x, t))
  have hinner : ∀ I, ∑ D : Finset (Slot m H T), c I D * ∫ x : Fin n → Space H T,
        Form.coeff I a x * (G.ysProd (Sy D) fy (realPart D) (x, t)
          * G.anchoredWeight 0 0 (x, t))
      = ∫ x : Fin n → Space H T, ∑ D : Finset (Slot m H T), c I D
        * (Form.coeff I a x * (G.ysProd (Sy D) fy (realPart D) (x, t)
          * G.anchoredWeight 0 0 (x, t))) := fun I => by
    simp only [← integral_const_mul]
    exact (integral_finsetSum _ fun D _ => hterm I D).symm
  rw [G.coeff_wA]
  simp only [hinner]
  rw [← integral_finsetSum _ fun I _ => integrable_finsetSum _ fun D _ => hterm I D]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [G.apply_anchoredForm_eq_sum (testFunctional K I) 0 0 ht x, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [hys, hzF]
  unfold c slotWeight
  ring

/-- **The coefficients of the integral of test data, term by term.** Let the coefficients of
the test form have the envelope of an auxiliary graph which, with the graph, is connected. Then
each coefficient of `Graph.wA` is bounded, for all positive Schwinger times, by a sum over the
coefficients `I` of the test form and the sets `D` of slots of a constant times the moduli of
the factors of the slots times the product over the greedy tree of the graph with the auxiliary
edges of `√t ^ (2 H + T)`. The constant of `(I, D)` vanishes with the constant of `D` for the
functional of `I`. -/
theorem Graph.uniform_coeff_wA {ι : Type} (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : ι → Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, UniformTests (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (fun j => Form.coeff I (a j)))
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H) :
    ∃ Q : Finset (PosDir n H T) → Finset (Slot m H T) → ℝ, (∀ I D, 0 ≤ Q I D)
      ∧ (∀ I D, G.slotConst (testFunctional K I) D = 0 → Q I D = 0)
      ∧ ∀ t : Fin m → ℝ, (∀ e, 0 < t e) → ∀ j,
        ‖Grassmann.coeff K (G.wA (a j) q t)‖
          ≤ ∑ I, ∑ D : Finset (Slot m H T), Q I D
              * ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
                * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → Space H T) → ℝ, g = fun x => Real.exp (-A.quad x τ) :=
    ⟨_, rfl⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x => hg ▸ (Real.exp_pos _).le
  have hgc : Continuous g := hg ▸ Real.continuous_exp.comp (A.continuous_quad τ).neg
  have ha' : ∀ I, UniformTests g (fun j => Form.coeff I (a j)) := fun I => hg ▸ ha I
  -- the constants: for the functions `y`, and for the Gaussian integral
  choose Cy hCy0 hCy using fun (I : Finset (PosDir n H T)) (N : ℕ) =>
    Graph.uniform_ysProd (m := m) hg0 hgc (ha' I) N
  obtain ⟨Cg, hCg0, hCg⟩ := G.integral_envelope_sProd_le (H := H) (T := T) A hGA hτ
  -- the index set of the functions `y` of a set of slots and of the word
  obtain ⟨Sy, hSy⟩ : ∃ Sy : Finset (Slot m H T) → Finset ((Fin m × Fin H) ⊕ Fin k),
      Sy = fun D => (holPart D).disjSum Finset.univ := ⟨_, rfl⟩
  obtain ⟨fy, hfy⟩ : ∃ fy : (Fin m × Fin H) ⊕ Fin k → Fin m × Fin H, fy = Sum.elim id q :=
    ⟨_, rfl⟩
  refine ⟨fun I D => ‖G.slotConst (testFunctional K I) D‖
      * (Cy I (Sy D).card * (Cg * ((realPart D).card.factorial : ℝ))),
    fun I D => mul_nonneg (norm_nonneg _)
      (mul_nonneg (hCy0 I _) (mul_nonneg hCg0 (Nat.cast_nonneg _))),
    fun I D h => by simp only [h, norm_zero, zero_mul], fun t ht j => ?_⟩
  have hGenv : G.GaussEnv t g := hg ▸ G.gaussEnv_append (H := H) (T := T) A hGA ht hτ
  -- the terms
  obtain ⟨c, hc⟩ : ∃ c : Finset (PosDir n H T) → Finset (Slot m H T) → ℂ, c = fun I D =>
      (-1) ^ k * (G.slotConst (testFunctional K I) D
        * ∏ i, if i ∈ D then slotNum i t else slotScale i t) := ⟨_, rfl⟩
  have hexp : Grassmann.coeff K (G.wA (a j) q t)
      = ∑ I, ∑ D : Finset (Slot m H T), c I D * ∫ x : Fin n → Space H T,
          Form.coeff I (a j) x * (G.ysProd (Sy D) fy (realPart D) (x, t)
            * G.anchoredWeight 0 0 (x, t)) := by
    rw [hc, hSy, hfy]
    exact G.coeff_wA_eq_sum K q ht fun I => hGenv.tame hg0 ((ha' I).each j)
  rw [hexp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => ?_)
  have hcn : ‖c I D‖ = ‖G.slotConst (testFunctional K I) D‖
      * ∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖ := by
    rw [hc]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have hI := hCy I (Sy D).card G t ht hGenv (Sy D) fy (realPart D) rfl j
  have hgI : ∫ x : Fin n → Space H T, g x * (‖G.sProd (realPart D) (x, t)‖
        * ‖G.anchoredWeight 0 0 ((x, t) : GraphSpace n m H T)‖)
      ≤ Cg * (((realPart D).card.factorial : ℝ)
        * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) := by
    have h := hCg t ht (realPart D)
    simpa only [hg] using h
  have hprod0 : 0 ≤ ∏ i : Slot m H T, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖ :=
    Finset.prod_nonneg fun i _ => by split_ifs <;> exact norm_nonneg _
  rw [norm_mul, hcn]
  calc ‖G.slotConst (testFunctional K I) D‖
        * (∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
        * ‖∫ x : Fin n → Space H T, Form.coeff I (a j) x
            * (G.ysProd (Sy D) fy (realPart D) (x, t) * G.anchoredWeight 0 0 (x, t))‖
      ≤ ‖G.slotConst (testFunctional K I) D‖
        * (∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
        * (Cy I (Sy D).card * (Cg * (((realPart D).card.factorial : ℝ)
          * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)))) :=
        mul_le_mul_of_nonneg_left
          (hI.trans (mul_le_mul_of_nonneg_left hgI (hCy0 I _)))
          (mul_nonneg (norm_nonneg _) hprod0)
    _ = ‖G.slotConst (testFunctional K I) D‖
          * (Cy I (Sy D).card * (Cg * ((realPart D).card.factorial : ℝ)))
        * ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
          * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) := by
        ring

/-- The estimate for one fixed test. -/
theorem Graph.exists_norm_coeff_wA_le (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin H) :
    ∃ Q : Finset (PosDir n H T) → Finset (Slot m H T) → ℝ, (∀ I D, 0 ≤ Q I D)
      ∧ (∀ I D, G.slotConst (testFunctional K I) D = 0 → Q I D = 0)
      ∧ ∀ t : Fin m → ℝ, (∀ e, 0 < t e) →
        ‖Grassmann.coeff K (G.wA a q t)‖
          ≤ ∑ I, ∑ D : Finset (Slot m H T), Q I D
              * ((∏ i, if i ∈ D then ‖slotNum i t‖ else ‖slotScale i t‖)
                * ∏ k' ∈ (G.append A).tree, Real.sqrt (Fin.append t τ k') ^ (2 * H + T)) := by
  obtain ⟨Q,h₀,hz,h⟩ := G.uniform_coeff_wA A hGA hτ (a := fun _ : Unit => a)
    (fun I => UniformTests.of_one (fun _ => (Real.exp_pos _).le) (ha I)) K q
  exact ⟨Q,h₀,hz,fun t ht => h t ht ()⟩

end HTProof

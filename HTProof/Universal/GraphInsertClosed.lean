module

public import HTProof.Universal.GraphInsert

/-!
# Statements U1 and U2 for the coefficients of the series in the shifts

Layer U of `SPEC.md`, section 3.3. No field appears here.

For a word `q` in the shifts, `∂_z^q ω_Γ(λ, z)` (`Graph.omegaD`) is the integral over the
positions of the graph integrand times a product of functions `-y_e^a`. The integrand contains
the one-form `dy_e^a` of each of these functions as a factor, so the product of `dy_e^a` with
it vanishes (`Graph.d_yCoord_mul_anchoredForm`) and the integrand times the product is closed
(`Graph.insert_closed`; no connectedness is needed for this). Hence, for a connected graph where all Schwinger times are positive:

* `Graph.omegaD_closed`: `∂_z^q ω_Γ` is closed (statement U1);
* `Graph.omegaD_euler`, `Graph.omegaD_dilate`: it is annihilated by the contraction with the
  Euler vector field and invariant under dilations (statement U2), so it descends to the
  projectivized Schwinger times;
* `Graph.omegaD_degree`: its degree is that of `ω_Γ`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The one-form `dy_e^a` times the graph integrand vanishes: the integrand contains it as a
factor. -/
theorem Graph.d_yCoord_mul_anchoredForm (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (e : Fin m) (a : Fin H) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    Form.d (graphFrame n m H T) (Form.ofFun fun p' => yCoord a (G.anchoredEdgeMap e p')) p
        * G.anchoredForm lam z p = 0 := by
  have hd : Form.d (graphFrame n m H T)
        (Form.ofFun fun p' => yCoord a (G.anchoredEdgeMap e p')) p
      = ExteriorAlgebra.ι ℂ ((graphFrame n m H T).symVec
          ((yD a (G.anchoredEdgeMap e p)).comp (G.anchoredEdgeMap e))) := by
    have h := Form.d_ofFun_eq_sym (graphFrame n m H T)
      ((hasFDerivAt_yCoord a (hp e).ne').comp p (G.anchoredEdgeMap e).hasFDerivAt)
    rw [← Frame.sym_eq_ι_symVec]
    exact h
  rw [hd, G.anchoredForm_apply lam z hp, mul_smul_comm,
    Grassmann.ι_mul_prod_map_ι_eq_zero, smul_zero]
  refine List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ?_⟩
  exact List.mem_append_left _ ((List.mem_ofFn).mpr ⟨a, rfl⟩)

/-- The graph integrand has differentiable coefficients where all Schwinger times are
positive. -/
theorem Graph.anchoredForm_diffAt (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T} (hp : ∀ e, 0 < p.2 e) :
    Form.DiffAt (G.anchoredForm lam z) p := by
  have hfun : G.anchoredForm (T := T) lam z
      = Form.ofFun (G.anchoredWeight lam z) * G.anchoredForms := by
    funext p'
    rw [G.anchoredForm_eq_smul, Pi.mul_apply, Form.ofFun, Algebra.smul_def]
  have hW : DifferentiableAt ℝ (G.anchoredWeight (H := H) (T := T) lam z) p := by
    have hf : G.anchoredWeight (H := H) (T := T) lam z = fun p' =>
        ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (G.anchoredExponent lam z p') :=
      funext fun p' => G.anchoredWeight_eq lam z p'
    rw [hf]
    exact (((G.poly1_anchoredExponent lam z).1 p.1 p.2 hp).cexp).const_mul _
  rw [hfun]
  exact Form.diffAt_mul (Form.diffAt_ofFun hW)
    fun K => (G.polyCoeff_anchoredForms K).1 p.1 p.2 hp

/-- The graph integrand times the factor of a word has differentiable coefficients where all
Schwinger times are positive. -/
theorem Graph.insert_diffAt (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) {p : GraphSpace n m H T}
    (hp : ∀ e, 0 < p.2 e) :
    Form.DiffAt (fun p' => G.zFactor q p' • G.anchoredForm lam z p') p := by
  have hfun : (fun p' : GraphSpace n m H T => G.zFactor q p' • G.anchoredForm lam z p')
      = Form.ofFun (G.zFactor q) * G.anchoredForm lam z := by
    funext p'
    rw [Pi.mul_apply, Form.ofFun, Algebra.smul_def]
  rw [hfun]
  exact Form.diffAt_mul (Form.diffAt_ofFun ((G.poly1_zFactor q).1 p.1 p.2 hp))
    (G.anchoredForm_diffAt lam z hp)

/-- The coefficients of the graph integrand times the factor of a word are dominated along the
positions, near each point where all Schwinger times are positive. -/
theorem Graph.insert_dominated (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) (K : Finset (GraphDir n m H T)) :
    FibreDominated volume
      (Form.coeff K (fun p => G.zFactor q p • G.anchoredForm (T := T) lam z p)) t₀ := by
  have h := (G.gauss1_insert hG lam z (Grassmann.coeff K) q).fibreDominated (μ := volume)
    isOpen_posTimes ht₀
  have hc : Form.coeff K (fun p : GraphSpace n m H T => G.zFactor q p • G.anchoredForm lam z p)
      = fun p => G.zFactor q p * Grassmann.coeff K (G.anchoredForm lam z p) := by
    funext p
    simp only [Form.coeff, map_smul, smul_eq_mul]
  rw [hc]
  exact h

/-- **The graph integrand times the factor of a word is closed** where all Schwinger times are
positive. -/
theorem Graph.insert_closed (G : Graph (n + 1) m)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) :
    ∀ (k : ℕ) (q : Fin k → Fin m × Fin H) {p : GraphSpace n m H T}, (∀ e, 0 < p.2 e) →
      Form.d (graphFrame n m H T)
        (fun p' => G.zFactor q p' • G.anchoredForm lam z p') p = 0 := by
  intro k
  induction k with
  | zero =>
    intro q p hp
    have hfun : (fun p' : GraphSpace n m H T => G.zFactor q p' • G.anchoredForm lam z p')
        = G.anchoredForm lam z := by
      funext p'
      rw [Graph.zFactor, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    rw [hfun]
    exact G.anchoredForm_closed lam z hp
  | succ k ih =>
    intro q p hp
    obtain ⟨tl, htl⟩ : ∃ tl : Fin k → Fin m × Fin H, tl = fun i => q i.succ := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : GraphSpace n m H T → ℂ,
        f = fun p' => yCoord (q 0).2 (G.anchoredEdgeMap (q 0).1 p') := ⟨_, rfl⟩
    have hfun : (fun p' : GraphSpace n m H T => G.zFactor q p' • G.anchoredForm lam z p')
        = Form.ofFun (fun p' => -f p')
          * fun p' => G.zFactor tl p' • G.anchoredForm lam z p' := by
      funext p'
      rw [Pi.mul_apply, Form.ofFun, ← Algebra.smul_def, smul_smul, Graph.zFactor,
        Fin.prod_univ_succ, hf, htl]
      rfl
    have hfd : DifferentiableAt ℝ f p := by
      rw [hf]
      exact ((hasFDerivAt_yCoord (q 0).2 (hp (q 0).1).ne').comp p
        (G.anchoredEdgeMap (q 0).1).hasFDerivAt).differentiableAt
    have hω : Form.DiffAt
        (fun p' : GraphSpace n m H T => G.zFactor tl p' • G.anchoredForm lam z p') p :=
      G.insert_diffAt lam z tl hp
    rw [hfun, Form.d_ofFun_mul _ hfd.fun_neg hω, ih tl hp, smul_zero, add_zero,
      Form.d_ofFun_neg]
    simp only [neg_mul, mul_smul_comm]
    rw [hf, G.d_yCoord_mul_anchoredForm lam z (q 0).1 (q 0).2 hp, neg_zero, smul_zero]

/-- For a connected graph, the coefficients of `∂_z^q ω_Γ` are differentiable where all
Schwinger times are positive. -/
theorem Graph.omegaD_diffAt (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) : Form.DiffAt (G.omegaD T lam z q) t₀ :=
  diffAt_fibreIntegral (G.insert_dominated hG lam z q ht₀)

/-- **Statement U1 of `SPEC.md` for the coefficients in the shifts.** For a connected graph,
`∂_z^q ω_Γ(λ, z)` is closed where all Schwinger times are positive. -/
theorem Graph.omegaD_closed (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.d (timeFrame m) (G.omegaD T lam z q) t₀ = 0 := by
  have hclosed : ∀ x : Fin n → Space H T, Form.d (graphFrame n m H T)
      (fun p => G.zFactor q p • G.anchoredForm lam z p) (x, t₀) = 0 :=
    fun x => G.insert_closed lam z k q (p := (x, t₀)) ht₀
  rw [Graph.omegaD, d_fibreIntegral (G.insert_dominated hG lam z q ht₀)]
  simp [fibreIntegral, hclosed, Grassmann.integral]

/-- **Statement U2 of `SPEC.md` for the coefficients in the shifts, first part.** Contraction
of `∂_z^q ω_Γ(λ, z)` with the Euler vector field `∑ₑ tₑ ∂/∂tₑ` vanishes. -/
theorem Graph.omegaD_euler (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Grassmann.eulerContract t (G.omegaD T lam z q t) = 0 := by
  have hint : ∀ K, Integrable (fun x : Fin n → Space H T => Grassmann.coeff K
      (G.zFactor q (x, t) • fibreMap n m H T (G.anchoredForm lam z (x, t)))) volume := by
    intro K
    have h := (G.gauss1_insert hG lam z (Grassmann.coeff K ∘ₗ fibreMap n m H T)
      q).integrable_fibre (μ := volume) ht
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_smul, smul_eq_mul, LinearMap.comp_apply]
  rw [G.omegaD_apply, ← Grassmann.integral_linear volume (Grassmann.eulerContract t) _ hint]
  have h0 : (fun x : Fin n → Space H T => Grassmann.eulerContract t
        (G.zFactor q (x, t) • fibreMap n m H T (G.anchoredForm lam z (x, t))))
      = fun _ => 0 :=
    funext fun x => by
      rw [map_smul, G.eulerContract_fibreMap_anchoredForm lam z (p := (x, t)) ht, smul_zero]
  rw [h0]
  simp [Grassmann.integral]

/-- **Statement U2 of `SPEC.md` for the coefficients in the shifts, second part.**
`∂_z^q ω_Γ(λ, z)` is invariant under the dilations `t ↦ c t` of the Schwinger times. -/
theorem Graph.omegaD_dilate (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) {c : ℝ} (hc : 0 < c) :
    Grassmann.dilate (c : ℂ) (G.omegaD T lam z q (c • t)) = G.omegaD T lam z q t := by
  have hframe : timeFrame m = coordFrame (Fin m) := rfl
  refine Form.dilate_eq (U := posTimes m) isOpen_posTimes
    (fun s hs c' hc' e => by simpa using mul_pos hc' (hs e))
    (fun s hs => G.omegaD_diffAt T hG lam z q hs) (fun s hs => ?_)
    (fun s hs => G.omegaD_euler T hG lam z q hs) ht hc
  rw [← hframe]
  exact G.omegaD_closed T hG lam z q hs

/-- **Statement U2 of `SPEC.md` for the coefficients in the shifts, the degree.** The
coefficient of `dt_I` in `∂_z^q ω_Γ(λ, z)` vanishes unless `|I| + (H + T) n = (H + T) m`. -/
theorem Graph.omegaD_degree (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (I : Finset (Fin m)) (hI : I.card + (H + T) * n ≠ (H + T) * m) :
    Grassmann.coeff I (G.omegaD T lam z q t) = 0 := by
  rw [G.coeff_omegaD]
  have h0 : ∀ x : Fin n → Space H T,
      (Grassmann.coeff I ∘ₗ fibreMap n m H T) (G.anchoredForm lam z (x, t)) = 0 := by
    intro x
    rw [LinearMap.comp_apply, G.anchoredForm_apply lam z (p := (x, t)) ht]
    refine coeff_fibreMap_prod _ _ I ?_
    have hlen : ((List.finRange m).flatMap fun e =>
        vecsAlong (graphFrame n m H T) (G.anchoredEdgeMap e) (x, t)).length = (H + T) * m := by
      simp [List.length_flatMap, vecsAlong_length, mul_comm]
    rw [hlen]
    exact hI
  simp [h0]

end HTProof

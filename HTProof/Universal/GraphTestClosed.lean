module

public import HTProof.Universal.GraphTestCont
public import HTProof.Universal.GraphInsertClosed
public import HTProof.Universal.GraphTest
public import HTProof.Universal.TestData

/-!
# Statement U1 for the integral of test data with a word of insertions

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(d). No field appears here.

The graph has its last vertex at the origin and the test form `a` has a Gaussian envelope along
auxiliary edges which, with the graph, are connected. With a word `q` of functions `-y_e^a`
inserted (`Graph.wA`), where all Schwinger times are positive:

* `Graph.test_dominated`: every coefficient of the integrand is dominated along the positions,
  with its derivative;
* `Graph.d_test`: the differential of the integrand is the integrand of `𝐝a`; the functions
  `-y_e^a` do not contribute because the integrand contains the one-forms `dy_e^a`;
* `Graph.wA_diffAt`, `Graph.d_wA`: the integral has differentiable coefficients and
  `d_t wA[a] = (-1)^((H+T) n) wA[𝐝a]`;
* `enveloped_d`: the coefficients of `𝐝a` have the envelope of those of `a`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- A derivative along a direction of a frame of an enveloped function is enveloped. -/
theorem Enveloped.frameDeriv {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {f : E → ℂ} (hf : Enveloped g f) (F : Frame E J) (j : J) :
    Enveloped g (F.deriv j f) :=
  (hf.fderiv_apply (F.re j)).add ((hf.fderiv_apply (F.im j)).const_mul Complex.I)

/-- The coefficients of the differential of a form with enveloped coefficients have the same
envelope. -/
theorem enveloped_d {g : (Fin n → Space H T) → ℝ}
    {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : ∀ I, Enveloped g (Form.coeff I a))
    (K : Finset (PosDir n H T)) :
    Enveloped g (Form.coeff K (Form.d (posFrame n H T) a)) := by
  rw [Form.coeff_d]
  exact Enveloped.sum _ _ fun j _ => Enveloped.sum _ _ fun I _ =>
    ((ha I).frameDeriv (posFrame n H T) j).const_mul _

/-- A constant linear functional of the integrand of test data, expanded in the coefficients of
the test form. -/
theorem Graph.apply_test_eq_sum (G : Graph (n + 1) m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ)
    (p : GraphSpace n m H T) :
    l (posEmbed (a p.1) * G.anchoredForm 0 0 p)
      = ∑ I, (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
          * (l ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial I)))
              (G.anchoredForms p) := by
  have hsum : (posEmbed (a p.1) : Grassmann (GraphDir n m H T))
      = ∑ I, Form.coeff I a p.1 • posEmbed (Grassmann.monomial I) := by
    conv_lhs => rw [Form.eq_sum_coeff a p.1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun I _ => map_smul _ _ _
  have hterm : ∀ I : Finset (PosDir n H T),
      l ((Form.coeff I a p.1 • posEmbed (Grassmann.monomial I)) * G.anchoredForm 0 0 p)
        = (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
          * (l ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial I)))
              (G.anchoredForms p) := by
    intro I
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, G.anchoredForm_eq_smul,
      smul_mul_smul_comm]
    simp only [map_smul, smul_eq_mul]
  rw [hsum, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun I _ => hterm I

section Envelope

variable (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
  {τ : Fin mA → ℝ} {a : Form (Fin n → Space H T) (PosDir n H T)}

/-- A constant linear functional of the integrand of test data, times the factor of a word, has
Gaussian bounds, with its derivative, uniformly over compact sets of positive Schwinger
times. -/
theorem Graph.gauss1_test (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (q : Fin k → Fin m × Fin H) :
    Gauss1 (posTimes m) (fun p : GraphSpace n m H T =>
      G.zFactor q p * l (posEmbed (a p.1) * G.anchoredForm 0 0 p)) := by
  have hterm : ∀ I : Finset (PosDir n H T), Gauss1 (posTimes m)
      (fun p : GraphSpace n m H T => (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
        * (G.zFactor q p * (l ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial I)))
            (G.anchoredForms p))) := fun I =>
    (G.gauss1_envelope_weight A hGA hτ (ha I)).mul_poly1
      ((G.poly1_zFactor q).mul
        ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply
          (l ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial I)))))
  have hfun : (fun p : GraphSpace n m H T =>
        G.zFactor q p * l (posEmbed (a p.1) * G.anchoredForm 0 0 p))
      = fun p => ∑ I ∈ (Finset.univ : Finset (Finset (PosDir n H T))),
        (Form.coeff I a p.1 * G.anchoredWeight 0 0 p)
          * (G.zFactor q p * (l ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial I)))
              (G.anchoredForms p)) := by
    funext p
    rw [G.apply_test_eq_sum a l p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [hfun]
  exact Gauss1.sum _ _ fun I _ => hterm I

/-- Each coefficient of the integrand of test data with a word of insertions is dominated along
the positions, with its derivative, near each point where all Schwinger times are positive. -/
theorem Graph.test_dominated (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (q : Fin k → Fin m × Fin H) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e)
    (K : Finset (GraphDir n m H T)) :
    FibreDominated volume (Form.coeff K (fun p : GraphSpace n m H T =>
      G.zFactor q p • (posEmbed (a p.1) * G.anchoredForm 0 0 p))) t₀ := by
  have h := (G.gauss1_test A hGA hτ ha (Grassmann.coeff K) q).fibreDominated (μ := volume)
    isOpen_posTimes ht₀
  have hc : Form.coeff K (fun p : GraphSpace n m H T =>
        G.zFactor q p • (posEmbed (a p.1) * G.anchoredForm 0 0 p))
      = fun p => G.zFactor q p * Grassmann.coeff K (posEmbed (a p.1) * G.anchoredForm 0 0 p) := by
    funext p
    simp only [Form.coeff, map_smul, smul_eq_mul]
  rw [hc]
  exact h

/-- **The integral of test data with a word of insertions has differentiable coefficients**
where all Schwinger times are positive. -/
theorem Graph.wA_diffAt (hGA : (G.append A).Connected) (hτ : ∀ b, 0 < τ b)
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (q : Fin k → Fin m × Fin H) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.DiffAt (G.wA a q) t₀ :=
  diffAt_fibreIntegral (G.test_dominated A hGA hτ ha q ht₀)

end Envelope

/-- **The differential of the integrand of test data with a word of insertions** is the
integrand of `𝐝a` with the same word, where all Schwinger times are positive. -/
theorem Graph.d_test (G : Graph (n + 1) m) {a : Form (Fin n → Space H T) (PosDir n H T)}
    (q : Fin k → Fin m × Fin H) {p : GraphSpace n m H T} (ha : Form.DiffAt a p.1)
    (hp : ∀ e, 0 < p.2 e) :
    Form.d (graphFrame n m H T)
        (fun p' => G.zFactor q p' • (posEmbed (a p'.1) * G.anchoredForm 0 0 p')) p
      = G.zFactor q p
        • (posEmbed (Form.d (posFrame n H T) a p.1) * G.anchoredForm 0 0 p) := by
  have hA := d_pullPos (m := m) ha
  have hfun : (fun p' : GraphSpace n m H T =>
        G.zFactor q p' • (posEmbed (a p'.1) * G.anchoredForm 0 0 p'))
      = pullPos a * fun p' => G.zFactor q p' • G.anchoredForm 0 0 p' := by
    funext p'
    rw [Pi.mul_apply, mul_smul_comm]
    rfl
  rw [hfun, Form.d_mul_of_closed _ hA.1 (G.insert_diffAt 0 0 q hp)
    (G.insert_closed 0 0 k q hp), hA.2]
  change pullPos (Form.d (posFrame n H T) a) p * (G.zFactor q p • G.anchoredForm 0 0 p) = _
  rw [mul_smul_comm]
  rfl

/-- **Statement U1 of `SPEC.md` for test data with a word of insertions**, with the last vertex
at the origin: `d_t wA[a] = (-1)^((H+T) n) wA[𝐝a]` where all Schwinger times are positive. -/
theorem Graph.d_wA (G : Graph (n + 1) m) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (q : Fin k → Fin m × Fin H) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.d (timeFrame m) (G.wA a q) t₀
      = (-1 : ℂ) ^ ((H + T) * n) • G.wA (Form.d (posFrame n H T) a) q t₀ := by
  have hd : ∀ x : Fin n → Space H T,
      Form.d (graphFrame n m H T)
          (fun p' => G.zFactor q p' • (posEmbed (a p'.1) * G.anchoredForm 0 0 p')) (x, t₀)
        = G.zFactor q (x, t₀)
          • (posEmbed (Form.d (posFrame n H T) a x) * G.anchoredForm 0 0 (x, t₀)) := fun x =>
    G.d_test q (p := (x, t₀)) (fun I => ((ha I).differentiable).differentiableAt) ht₀
  rw [Graph.wA, d_fibreIntegral (G.test_dominated A hGA hτ ha q ht₀)]
  simp only [Graph.wA, fibreIntegral, hd]

end HTProof

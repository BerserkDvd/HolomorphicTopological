module

public import HTProof.Universal.GraphBound
public import HTProof.Universal.PropagatorHeat
public import HTProof.Analysis.Growth
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statement U1 for plane-wave data

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.u1a` proves the proposition `Graph.U1a`: for a connected graph, the form `ω_Γ(λ, z)` is
closed where all Schwinger times are positive.

The graph integrand with the last vertex at the origin is closed (`Graph.anchoredForm_closed`).
It is the weight of `Graph.anchoredWeight` times an ordered product of one-forms whose
coefficients have polynomial growth in the positions. For a connected graph the weight has a
Gaussian bound (`Graph.exists_weight_bound`), so the coefficients of the integrand and their
derivatives are dominated by an integrable function of the positions, and fibre integration
commutes with the differential (`Form.d_fibre`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- The Schwinger times which are all positive. -/
def posTimes (m : ℕ) : Set (Fin m → ℝ) := {t | ∀ e, 0 < t e}

theorem isOpen_posTimes : IsOpen (posTimes m) := by
  have h : posTimes m = ⋂ e, {t : Fin m → ℝ | 0 < t e} := by
    ext t
    simp [posTimes]
  rw [h]
  exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)

/-- A compact set of positive Schwinger times lies in a box `[δ, M]^m` with `δ > 0`. -/
theorem exists_box {S : Set (Fin m → ℝ)} (hS : IsCompact S) (hSU : S ⊆ posTimes m) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ t ∈ S, ∀ e, δ ≤ t e ∧ t e ≤ M := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have hδ : ∀ e : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, δ ≤ t e := fun e =>
    hS.exists_forall_le' (continuous_apply e).continuousOn (a := 0) fun t ht => hSU ht e
  choose δ hδ0 hδ using hδ
  have hmin : ∀ s : Finset (Fin m), ∃ d : ℝ, 0 < d ∧ ∀ e ∈ s, d ≤ δ e := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      obtain ⟨d, hd, h⟩ := ih
      refine ⟨min d (δ a), lt_min hd (hδ0 a), fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h e he)
  obtain ⟨d, hd, h⟩ := hmin Finset.univ
  refine ⟨d, max R 1, hd, lt_max_of_lt_right one_pos, fun t ht e =>
    ⟨(h e (Finset.mem_univ e)).trans (hδ e t ht), ?_⟩⟩
  exact ((le_abs_self _).trans (norm_le_pi_norm t e)).trans ((hR t ht).trans (le_max_left _ _))

section Coordinates

variable (φ : GraphSpace n m H T →L[ℝ] SpaceTime H T) (e : Fin m)

/-- The function `y^a` along a map whose Schwinger time is that of the edge `e`. -/
theorem poly2_yCoord (hφ : ∀ p, (φ p).2 = p.2 e) (a : Fin H) :
    Poly2 (posTimes m) (fun p : GraphSpace n m H T => yCoord a (φ p)) := by
  have hinv : ContDiffOn ℝ 2 (fun t : Fin m → ℝ => ((t e : ℝ) : ℂ)⁻¹) (posTimes m) :=
    ContDiffOn.inv ((Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) e).contDiff).contDiffOn)
      fun t ht => Complex.ofReal_ne_zero.mpr (ht e).ne'
  have h := (Poly2.linear (U := posTimes m) ((cxbar a).comp φ)).mul isOpen_posTimes
    (Poly2.of_base (X := Fin n → Space H T) isOpen_posTimes hinv)
  have hfun : (fun p : GraphSpace n m H T => yCoord a (φ p))
      = fun p => ((cxbar a).comp φ) p * ((p.2 e : ℝ) : ℂ)⁻¹ := by
    funext p
    simp [yCoord, hφ, div_eq_mul_inv]
  rw [hfun]
  exact h

/-- The function `s^b` along a map whose Schwinger time is that of the edge `e`. -/
theorem poly2_sCoord (hφ : ∀ p, (φ p).2 = p.2 e) (b : Fin T) :
    Poly2 (posTimes m) (fun p : GraphSpace n m H T => sCoord b (φ p)) := by
  have hsqrt : ContDiffOn ℝ 2 (fun t : Fin m → ℝ => (Real.sqrt (t e))⁻¹) (posTimes m) :=
    ContDiffOn.inv (ContDiffOn.sqrt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) e).contDiff.contDiffOn
        fun t ht => (ht e).ne')
      fun t ht => (Real.sqrt_pos.mpr (ht e)).ne'
  have hinv : ContDiffOn ℝ 2 (fun t : Fin m → ℝ => (((Real.sqrt (t e))⁻¹ : ℝ) : ℂ))
      (posTimes m) := Complex.ofRealCLM.contDiff.comp_contDiffOn hsqrt
  have h := (Poly2.linear (U := posTimes m) ((cr b).comp φ)).mul isOpen_posTimes
    (Poly2.of_base (X := Fin n → Space H T) isOpen_posTimes hinv)
  have hfun : (fun p : GraphSpace n m H T => sCoord b (φ p))
      = fun p => ((cr b).comp φ) p * (((Real.sqrt (p.2 e))⁻¹ : ℝ) : ℂ) := by
    funext p
    simp [sCoord, hφ, div_eq_mul_inv]
  rw [hfun]
  exact h

/-- The one-forms of the propagator along a map whose Schwinger time is that of the edge `e`
have coefficients of polynomial growth in the positions. -/
theorem polyCoeff_formsAlong (hφ : ∀ p, (φ p).2 = p.2 e) :
    ∀ u ∈ formsAlong (graphFrame n m H T) φ, Form.PolyCoeff (posTimes m) u := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · rw [List.mem_ofFn] at h
    obtain ⟨a, rfl⟩ := h
    exact Form.PolyCoeff.d_ofFun isOpen_posTimes (poly2_yCoord φ e hφ a) _
  · rw [List.mem_ofFn] at h
    obtain ⟨b, rfl⟩ := h
    exact Form.PolyCoeff.d_ofFun isOpen_posTimes (poly2_sCoord φ e hφ b) _

end Coordinates

/-- The exponent of the product of the weights of the propagators along a family of maps. -/
noncomputable def exponentSum (φ : Fin m → GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) : ℂ :=
  ∑ e, (-(∑ b, sCoord b (φ e p) ^ 2) - ∑ a, ((φ e p).1.1 a + z e a) * yCoord a (φ e p))

/-- The product of the weights is a constant times the exponential of the exponent. -/
theorem prod_weightAt_eq (φ : Fin m → GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) :
    ∏ e, weightAt (z e) (φ e p)
      = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (exponentSum φ z p) := by
  simp only [weightAt, exponentSum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Complex.exp_sum]

/-- The exponent has polynomial growth in the positions, with its derivative, if the Schwinger
time of each map is that of its edge. -/
theorem poly1_exponentSum (φ : Fin m → GraphSpace n m H T →L[ℝ] SpaceTime H T)
    (hφ : ∀ e p, (φ e p).2 = p.2 e) (z : Fin m → Fin H → ℂ) :
    Poly1 (posTimes m) (exponentSum φ z) := by
  change Poly1 (posTimes m) (fun p : GraphSpace n m H T =>
    ∑ e, (-(∑ b, sCoord b (φ e p) ^ 2) - ∑ a, ((φ e p).1.1 a + z e a) * yCoord a (φ e p)))
  refine Poly1.sum _ _ fun e _ => Poly1.sub (Poly1.neg (Poly1.sum _ _ fun b _ => ?_))
    (Poly1.sum _ _ fun a _ => ?_)
  · have h := (poly2_sCoord (φ e) e (hφ e) b).1
    simpa [pow_two] using h.mul h
  · exact ((Poly1.linear ((cx a).comp (φ e))).add (Poly1.const (z e a))).mul
      (poly2_yCoord (φ e) e (hφ e) a).1

/-- The exponent of the weight of the graph integrand with the last vertex at the origin. -/
noncomputable def Graph.anchoredExponent (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) : ℂ :=
  (∑ v, ∑ a, lam v a * (p.1 v).1 a) + exponentSum (fun e => G.anchoredEdgeMap e) z p

/-- The weight of the graph integrand is a constant times the exponential of its exponent. -/
theorem Graph.anchoredWeight_eq (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (p : GraphSpace n m H T) :
    G.anchoredWeight lam z p
      = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (G.anchoredExponent lam z p) := by
  simp only [Graph.anchoredWeight, planeWave, Graph.anchoredExponent,
    prod_weightAt_eq (fun e => G.anchoredEdgeMap e) z p, Complex.exp_add]
  ring

/-- The exponent has polynomial growth in the positions, with its derivative. -/
theorem Graph.poly1_anchoredExponent (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) :
    Poly1 (posTimes m) (G.anchoredExponent (H := H) (T := T) lam z) := by
  change Poly1 (posTimes m) (fun p : GraphSpace n m H T =>
    (∑ v, ∑ a, lam v a * (p.1 v).1 a) + exponentSum (fun e => G.anchoredEdgeMap e) z p)
  refine Poly1.add ?_ (poly1_exponentSum _ (fun e p => rfl) z)
  exact Poly1.sum _ _ fun v _ => Poly1.sum _ _ fun a _ =>
    (Poly1.linear (posCoord v a)).const_mul (lam v a)

/-- For a connected graph, the weight of the graph integrand and its derivative have Gaussian
bounds in the positions, uniformly for Schwinger times in a compact set of positive times. -/
theorem Graph.gauss1_anchoredWeight (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) :
    Gauss1 (posTimes m) (G.anchoredWeight (H := H) (T := T) lam z) := by
  have hfun : G.anchoredWeight (H := H) (T := T) lam z = fun p =>
      ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m * exp (G.anchoredExponent lam z p) :=
    funext fun p => G.anchoredWeight_eq lam z p
  rw [hfun]
  refine Gauss1.const_mul_exp _ (G.poly1_anchoredExponent lam z) fun S hS hSU => ?_
  obtain ⟨δ, M, hδ, hM, hbox⟩ := exists_box hS hSU
  obtain ⟨B, c, hc, hb⟩ := G.exists_weight_bound (H := H) (T := T) hG lam z hδ hM
  refine ⟨B, c, 1, hc, fun x t ht => ?_⟩
  have h := hb (x, t) fun e => hbox t ht e
  rw [G.anchoredWeight_eq lam z (x, t)] at h
  rw [one_mul]
  exact h

instance : (volume : Measure (Fin n → Space H T)).IsAddHaarMeasure := by
  rw [volume_pi]
  exact Measure.pi.isAddHaarMeasure _

/-- No `dt_e` is among the differentials of the positions. -/
theorem time_notMem_posList (e : Fin m) :
    (GraphDir.time e : GraphDir n m H T) ∉ GraphDir.posList := by
  simp [GraphDir.posList, GraphDir.pos, GraphDir.time]

/-- The part in the differentials of the Schwinger times of `dt_e` is the generator `e`. -/
theorem timePart_θ_time (e : Fin m) :
    timePart (Grassmann.θ (GraphDir.time e : GraphDir n m H T)) = Grassmann.θ e := by
  simp only [timePart, Grassmann.θ, ExteriorAlgebra.map_apply_ι]
  congr 1
  funext e'
  simp [LinearMap.funLeft_apply, Pi.single_apply, GraphDir.time]

/-- There are `(H + T) n` differentials of the positions of `n` vertices. -/
theorem posList_length : (GraphDir.posList : List (GraphDir n m H T)).length = (H + T) * n := by
  simp [GraphDir.posList, List.length_flatMap, mul_comm]

/-- The constant linear map of `fibreIntegral`: Berezin integration over the differentials of
the positions, the part in the differentials of the Schwinger times, and the normalization. -/
noncomputable def fibreMap (n m H T : ℕ) : Grassmann (GraphDir n m H T) →ₗ[ℂ] Grassmann (Fin m) :=
  ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ)
    • (timePart.toLinearMap ∘ₗ Grassmann.berezin GraphDir.posList)

theorem fibreMap_apply (η : Grassmann (GraphDir n m H T)) :
    fibreMap n m H T η = ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ)
      • timePart (Grassmann.berezin GraphDir.posList η) := rfl

/-- The integral over the positions is a fibre integral in the sense of
`HTProof.Analysis.FibreIntegral`. -/
theorem fibreIntegral_eq_fibre (ω : Form (GraphSpace n m H T) (GraphDir n m H T)) :
    fibreIntegral ω = Form.fibre volume (fibreMap n m H T) ω := by
  funext t
  simp only [fibreIntegral, Form.fibre, fibreMap_apply]
  rw [Grassmann.integral_const_smul]

/-- The integral over the positions of a form with dominated coefficients has differentiable
coefficients. -/
theorem diffAt_fibreIntegral {ω : Form (GraphSpace n m H T) (GraphDir n m H T)}
    {t₀ : Fin m → ℝ} (hdom : ∀ K, FibreDominated volume (Form.coeff K ω) t₀) :
    Form.DiffAt (fibreIntegral ω) t₀ := by
  rw [fibreIntegral_eq_fibre]
  exact Form.diffAt_fibre _ hdom

/-- **Integration over the positions commutes with the differential**, for a form on
`GraphSpace` whose coefficients are dominated near `t₀`. The sign comes from moving each `dt_e`
past the `(H + T) n` differentials of the positions. -/
theorem d_fibreIntegral {ω : Form (GraphSpace n m H T) (GraphDir n m H T)} {t₀ : Fin m → ℝ}
    (hdom : ∀ K, FibreDominated volume (Form.coeff K ω) t₀) :
    Form.d (timeFrame m) (fibreIntegral ω) t₀
      = (-1 : ℂ) ^ ((H + T) * n) • fibreIntegral (Form.d (graphFrame n m H T) ω) t₀ := by
  set c₀ : ℂ := ((Real.pi ^ (-((H * n : ℕ) : ℝ)) : ℝ) : ℂ) with hc₀
  set ε : ℂ := (-1 : ℂ) ^ ((H + T) * n) with hεdef
  have hε : ε * ε = 1 := by
    rw [hεdef, ← mul_pow]
    simp
  -- the fibre map moves `dt_e` to the left with the sign `ε`
  have hL : ∀ (e : Fin m) (η : Grassmann (GraphDir n m H T)),
      Grassmann.θ e * fibreMap n m H T η
        = ε • fibreMap n m H T (Grassmann.θ (GraphDir.time e) * η) := by
    intro e η
    have h1 : fibreMap n m H T (Grassmann.θ (GraphDir.time e) * η)
        = (c₀ * ε) • (Grassmann.θ e * timePart (Grassmann.berezin GraphDir.posList η)) := by
      rw [fibreMap_apply, Grassmann.berezin_θ_mul _ _ (time_notMem_posList e), posList_length,
        map_smul, map_mul, timePart_θ_time, smul_smul]
    rw [h1, fibreMap_apply, mul_smul_comm, smul_smul]
    congr 1
    linear_combination (-c₀) * hε
  have hbase : ∀ e : Fin m,
      (graphFrame n m H T).re (GraphDir.time e) = (0, (timeFrame m).re e)
        ∧ (graphFrame n m H T).im (GraphDir.time e) = (0, (timeFrame m).im e) :=
    fun e => ⟨rfl, rfl⟩
  have hfib : ∀ j : GraphDir n m H T, j ∉ Set.range (GraphDir.time (n := n) (H := H) (T := T)) →
      ((graphFrame n m H T).re j).2 = 0 ∧ ((graphFrame n m H T).im j).2 = 0 := by
    refine Lex.rec ?_
    rintro (p | e) hj
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨e, rfl⟩ hj
  have hinj : Function.Injective (GraphDir.time : Fin m → GraphDir n m H T) := fun e e' h => by
    simpa [GraphDir.time] using h
  rw [fibreIntegral_eq_fibre, fibreIntegral_eq_fibre]
  exact Form.d_fibre (μ := (volume : Measure (Fin n → Space H T))) (graphFrame n m H T)
    (timeFrame m) GraphDir.time hinj hbase hfib (fibreMap n m H T) ε hL hdom

/-- For a connected graph, the coefficients of the graph integrand with the last vertex at the
origin, and their derivatives, are dominated by an integrable function of the positions, near
each point where all Schwinger times are positive. -/
theorem Graph.anchoredForm_dominated (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e)
    (K : Finset (GraphDir n m H T)) :
    FibreDominated volume (Form.coeff K (G.anchoredForm lam z)) t₀ := by
  have hform : G.anchoredForm (T := T) lam z = Form.ofFun (G.anchoredWeight lam z)
      * (List.ofFn fun e =>
          formsAlong (graphFrame n m H T) (G.anchoredEdgeMap e)).flatten.prod :=
    prodAlong_eq (graphFrame n m H T) (fun e => G.anchoredEdgeMap e) z (planeWave lam)
  have hQ : Form.PolyCoeff (posTimes m) (List.ofFn fun e =>
      formsAlong (graphFrame n m H T) (G.anchoredEdgeMap (H := H) (T := T) e)).flatten.prod := by
    refine Form.PolyCoeff.list_prod _ fun u hu => ?_
    obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    rw [List.mem_ofFn] at hl
    obtain ⟨e, rfl⟩ := hl
    exact polyCoeff_formsAlong (G.anchoredEdgeMap e) e (fun p => rfl) u hul
  rw [hform]
  exact (Form.gauss1_coeff_ofFun_mul (G.gauss1_anchoredWeight hG lam z) hQ K).fibreDominated
    isOpen_posTimes ht₀

/-- For a connected graph, the coefficients of `ω_Γ(λ, z)` are differentiable where all
Schwinger times are positive. So the differential in `Graph.u1a` is the differential of
differentiable coefficients. -/
theorem Graph.omega_diffAt (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.DiffAt (G.omega T lam z) t₀ :=
  diffAt_fibreIntegral (G.anchoredForm_dominated hG lam z ht₀)

/-- **Statement U1 of `SPEC.md` for plane-wave data.** For a connected graph, the form
`ω_Γ(λ, z)` is closed where all Schwinger times are positive. -/
theorem Graph.u1a (G : Graph (n + 1) m) (H T : ℕ) : G.U1a H T := by
  intro hG lam z t₀ ht₀
  have hclosed : ∀ x : Fin n → Space H T,
      Form.d (graphFrame n m H T) (G.anchoredForm lam z) (x, t₀) = 0 :=
    fun x => G.anchoredForm_closed lam z (p := (x, t₀)) ht₀
  rw [Graph.omega, d_fibreIntegral (G.anchoredForm_dominated hG lam z ht₀)]
  simp [fibreIntegral, hclosed, Grassmann.integral]

end HTProof

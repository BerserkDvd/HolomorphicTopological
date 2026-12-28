module

public import HTProof.Universal.GraphClosed
public import HTProof.Analysis.Leibniz

/-!
# Statement U1 for test data

Layer U of `SPEC.md`, section 3.3. No field appears here.

`Graph.u1b` proves the proposition `Graph.U1b`: for a connected graph and a test form `a` on
the positions, `d_t w_Γ[a] = (-1)^((H+T) n) w_Γ[𝐝a]` where all Schwinger times are positive.

The form `Ω_Γ[a]` is the test form, as a form on positions and Schwinger times, times the
ordered product of the propagators, which is closed. So its differential is `Ω_Γ[𝐝a]`
(`Form.d_mul_of_closed`). The coefficients of `Ω_Γ[a]` are dominated because `a` vanishes
unless the position of one vertex lies in a compact set, and for a connected graph the weights
decay in all the differences of the positions (`exists_prod_weightAt_bound`). Then integration
over the positions commutes with the differential (`d_fibreIntegral`).
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T : ℕ}

/-- A sum over the generators of forms on `GraphSpace`: the differentials of the positions,
then those of the Schwinger times. -/
theorem sum_graphDir {A : Type*} [AddCommMonoid A] (g : GraphDir n m H T → A) :
    ∑ j, g j = ∑ q : PosDir n H T, g (Sum.inlₗ q) + ∑ e : Fin m, g (Sum.inrₗ e) := by
  rw [← Equiv.sum_comp toLex g, Fintype.sum_sum_type]

/-- The differential of a position coordinate, as a generator of forms on `GraphSpace`. -/
theorem posEmbed_θ (q : PosDir n H T) :
    posEmbed (m := m) (Grassmann.θ q) = Grassmann.θ (Sum.inlₗ q : GraphDir n m H T) := by
  simp only [posEmbed, Grassmann.θ, ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  revert j
  refine Lex.rec ?_
  rintro (p | e)
  · simp [Pi.single_apply, Sum.inlₗ]
  · simp [Sum.inlₗ]

/-- A form on the positions, as a form on the positions and the Schwinger times. -/
noncomputable def pullPos (a : Form (Fin n → Space H T) (PosDir n H T)) :
    Form (GraphSpace n m H T) (GraphDir n m H T) :=
  fun p => posEmbed (a p.1)

theorem Graph.testForm_eq (G : Graph n m) (a : Form (Fin n → Space H T) (PosDir n H T))
    (z : Fin m → Fin H → ℂ) :
    G.testForm a z = pullPos a
      * (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod :=
  rfl

theorem pullPos_eq_sum (a : Form (Fin n → Space H T) (PosDir n H T)) :
    (pullPos a : Form (GraphSpace n m H T) (GraphDir n m H T))
      = fun p => ∑ K, Form.coeff K a p.1 • posEmbed (Grassmann.monomial K) := by
  funext p
  simp only [pullPos]
  conv_lhs => rw [Form.eq_sum_coeff a p.1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun K _ => map_smul _ _ _

/-- The derivative of a function of the positions along the direction of a position
differential. -/
theorem frameDeriv_fst_pos (c : (Fin n → Space H T) → ℂ) {p : GraphSpace n m H T}
    (hc : DifferentiableAt ℝ c p.1) (q : PosDir n H T) :
    (graphFrame n m H T).deriv (Sum.inlₗ q) (fun p' : GraphSpace n m H T => c p'.1) p
      = (posFrame n H T).deriv q c p.1 := by
  have h : HasFDerivAt (fun p' : GraphSpace n m H T => c p'.1)
      ((fderiv ℝ c p.1).comp (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))) p :=
    hc.hasFDerivAt.comp p hasFDerivAt_fst
  rw [Frame.deriv_of_hasFDerivAt _ _ h]
  rfl

/-- The derivative of a function of the positions along a Schwinger time vanishes. -/
theorem frameDeriv_fst_time (c : (Fin n → Space H T) → ℂ) {p : GraphSpace n m H T}
    (hc : DifferentiableAt ℝ c p.1) (e : Fin m) :
    (graphFrame n m H T).deriv (Sum.inrₗ e) (fun p' : GraphSpace n m H T => c p'.1) p = 0 := by
  have h : HasFDerivAt (fun p' : GraphSpace n m H T => c p'.1)
      ((fderiv ℝ c p.1).comp (ContinuousLinearMap.fst ℝ (Fin n → Space H T) (Fin m → ℝ))) p :=
    hc.hasFDerivAt.comp p hasFDerivAt_fst
  rw [Frame.deriv_of_hasFDerivAt _ _ h]
  change (fderiv ℝ c p.1) (0 : Fin n → Space H T)
    + I * (fderiv ℝ c p.1) (0 : Fin n → Space H T) = 0
  simp

/-- The differential of a form on the positions, taken on the positions and the Schwinger
times, is the differential on the positions. -/
theorem d_pullPos {a : Form (Fin n → Space H T) (PosDir n H T)} {p : GraphSpace n m H T}
    (ha : Form.DiffAt a p.1) :
    Form.DiffAt (pullPos a : Form (GraphSpace n m H T) (GraphDir n m H T)) p
      ∧ Form.d (graphFrame n m H T) (pullPos a) p = pullPos (Form.d (posFrame n H T) a) p := by
  have hdiff : ∀ K, DifferentiableAt ℝ
      (fun p' : GraphSpace n m H T => Form.coeff K a p'.1) p :=
    fun K => (ha K).comp p differentiableAt_fst
  rw [pullPos_eq_sum]
  refine ⟨Form.diffAt_sum_smul _ _ _ fun K _ => hdiff K, ?_⟩
  have hmap : ∀ j, Form.mapCoeff ((graphFrame n m H T).deriv j)
        (fun p' : GraphSpace n m H T =>
          ∑ K, Form.coeff K a p'.1 • posEmbed (m := m) (Grassmann.monomial K)) p
      = ∑ K, (graphFrame n m H T).deriv j
          (fun p' : GraphSpace n m H T => Form.coeff K a p'.1) p
            • posEmbed (Grassmann.monomial K) := fun j =>
    Form.mapCoeff_deriv_sum_smul _ j Finset.univ _ _ fun K _ => hdiff K
  simp only [Form.d, Form.dOn, hmap]
  rw [sum_graphDir]
  simp only [frameDeriv_fst_pos _ (ha _), frameDeriv_fst_time _ (ha _), zero_smul,
    Finset.sum_const_zero, mul_zero, add_zero]
  simp only [pullPos, Form.dOn, map_sum, map_mul, posEmbed_θ, Form.mapCoeff,
    Form.ofCoeff, map_smul]

/-- For a connected graph and a test form, the coefficients of `Ω_Γ[a]` and their derivatives
are dominated by an integrable function of the positions, near each point where all Schwinger
times are positive. -/
theorem Graph.testForm_dominated (G : Graph n m) (hG : G.Connected)
    {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : IsTestData a)
    (z : Fin m → Fin H → ℂ) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e)
    (K : Finset (GraphDir n m H T)) :
    FibreDominated volume (Form.coeff K (G.testForm a z)) t₀ := by
  obtain ⟨hsmooth, hbdd, v₀, Kc, hKc, hsupp⟩ := ha
  set Q : Form (GraphSpace n m H T) (GraphDir n m H T) :=
    (List.ofFn fun e => formsAlong (graphFrame n m H T) (G.edgeMap e)).flatten.prod with hQdef
  set κ : ℂ := ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m with hκ
  set u : GraphSpace n m H T → ℂ := exponentSum (fun e => G.edgeMap e) z with hu
  have hφ : ∀ e (p : GraphSpace n m H T), (G.edgeMap e p).2 = p.2 e := fun e p => rfl
  have hQ : Form.PolyCoeff (posTimes m) Q := by
    refine Form.PolyCoeff.list_prod _ fun w hw => ?_
    obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
    rw [List.mem_ofFn] at hl
    obtain ⟨e, rfl⟩ := hl
    exact polyCoeff_formsAlong (G.edgeMap e) e (hφ e) w hwl
  -- the coefficient as a sum over the coefficients of the test form
  have hcoef : Form.coeff K (G.testForm a z) = fun p => ∑ K',
      (Form.coeff K' a p.1 * (κ * exp (u p)))
        * (Grassmann.coeff K ∘ₗ LinearMap.mulLeft ℂ (posEmbed (Grassmann.monomial K')))
            (Q p) := by
    funext p
    have hP : (List.ofFn fun e =>
        propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod p
        = (κ * exp (u p)) • Q p := by
      rw [prodAlong_eq' (graphFrame n m H T) (fun e => G.edgeMap e) z]
      simp only [Pi.mul_apply, Form.ofFun, ← Algebra.smul_def]
      rw [prod_weightAt_eq]
    have hT : G.testForm a z p = posEmbed (a p.1) * ((κ * exp (u p)) • Q p) := by
      rw [Graph.testForm_eq, Pi.mul_apply, hP]
      rfl
    rw [show Form.coeff K (G.testForm a z) p = Grassmann.coeff K (G.testForm a z p) from rfl,
      hT]
    conv_lhs => rw [Form.eq_sum_coeff a p.1]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_smul_comm, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, smul_eq_mul]
  rw [hcoef]
  refine (Gauss1.sum _ _ fun K' _ =>
    (Gauss1.mul_poly1 ?_ (hQ.linear_apply _))).fibreDominated isOpen_posTimes ht₀
  refine Gauss1.of_supported κ {x | x v₀ ∈ Kc} (poly1_exponentSum _ hφ z) ?_ ?_ ?_
  · -- the coefficient of the test form is bounded with its derivative
    obtain ⟨C, hC⟩ := hbdd K' 0
    obtain ⟨C', hC'⟩ := hbdd K' 1
    exact Poly1.of_fibre ((hsmooth K').differentiable (by simp))
      (fun x => by simpa [norm_iteratedFDeriv_zero] using hC x)
      (fun x => by simpa [norm_iteratedFDeriv_one] using hC' x)
  · -- it vanishes, with its derivative, where the vertex `v₀` is outside the compact set
    intro x hx t _
    have hcont : Continuous fun p : GraphSpace n m H T => p.1 v₀ :=
      (continuous_apply v₀).comp continuous_fst
    have hopen : IsOpen {p : GraphSpace n m H T | p.1 v₀ ∉ Kc} :=
      hcont.isOpen_preimage Kcᶜ hKc.isClosed.isOpen_compl
    have hev : (fun p : GraphSpace n m H T => Form.coeff K' a p.1)
        =ᶠ[nhds (x, t)] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds
        (show (x, t) ∈ {p : GraphSpace n m H T | p.1 v₀ ∉ Kc} from hx)] with p hp
      simp [Form.coeff, hsupp p.1 hp]
    refine ⟨by simp [Form.coeff, hsupp x hx], ?_⟩
    rw [hev.fderiv_eq]
    simp
  · -- the Gaussian bound of the weights over the region
    intro S hS hSU
    obtain ⟨δ, M, hδ, hM, hbox⟩ := exists_box hS hSU
    obtain ⟨Kg, hKg, hnorm⟩ := G.exists_norm_le_diff (H := H) (T := T) hG v₀
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    obtain ⟨B, c, C, hc, hb⟩ := exists_prod_weightAt_bound (G.diff (H := H) (T := T))
      {x | x v₀ ∈ Kc} hKg (R := R)
      (fun x hx => (hnorm x).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hR _ hx)) hKg.le)) z hδ hM
    refine ⟨B, c, C, hc, fun x hx t ht => ?_⟩
    have h := hb x hx t (hbox t ht)
    rw [← prod_weightAt_eq (fun e => G.edgeMap e) z (x, t)]
    exact h

/-- Where all Schwinger times are positive, the differential of `Ω_Γ[a]` is `Ω_Γ[𝐝a]`, for a
form `a` with differentiable coefficients. -/
theorem Graph.d_testForm (G : Graph n m) {a : Form (Fin n → Space H T) (PosDir n H T)}
    (z : Fin m → Fin H → ℂ) {p : GraphSpace n m H T} (ha : Form.DiffAt a p.1)
    (hp : ∀ e, 0 < p.2 e) :
    Form.d (graphFrame n m H T) (G.testForm a z) p
      = G.testForm (Form.d (posFrame n H T) a) z p := by
  have hA := d_pullPos (m := m) ha
  set P : Form (GraphSpace n m H T) (GraphDir n m H T) :=
    (List.ofFn fun e => propagatorAlong (graphFrame n m H T) (G.edgeMap e) (z e)).prod
    with hPdef
  have hφ : ∀ e (p : GraphSpace n m H T), (G.edgeMap e p).2 = p.2 e := fun e p => rfl
  -- the product of the propagators is closed
  have hclosed : Form.d (graphFrame n m H T) P p = 0 := by
    have h := prodAlong_closed (graphFrame n m H T) (fun e => G.edgeMap e) z (fun _ => 1)
      (p := p) hp (fun e a => G.edgeMap_hol e a)
      (fun S => ⟨differentiableAt_const _, 0, S.zero_mem, by
        rw [Form.d_ofFun _ (differentiableAt_const _)]
        simp [Frame.deriv_const]⟩)
    have h1 : (Form.ofFun (fun _ : GraphSpace n m H T => (1 : ℂ))
        : Form (GraphSpace n m H T) (GraphDir n m H T)) = 1 := by
      funext x
      simp [Form.ofFun]
    rwa [h1, one_mul] at h
  -- and has differentiable coefficients
  have hPdiff : Form.DiffAt P p := by
    rw [hPdef, prodAlong_eq' (graphFrame n m H T) (fun e => G.edgeMap e) z]
    have hQ : Form.PolyCoeff (posTimes m)
        (List.ofFn fun e => formsAlong (graphFrame n m H T)
          (G.edgeMap (H := H) (T := T) e)).flatten.prod := by
      refine Form.PolyCoeff.list_prod _ fun w hw => ?_
      obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
      rw [List.mem_ofFn] at hl
      obtain ⟨e, rfl⟩ := hl
      exact polyCoeff_formsAlong (G.edgeMap e) e (hφ e) w hwl
    have hW : DifferentiableAt ℝ
        (fun q : GraphSpace n m H T => ∏ e, weightAt (z e) (G.edgeMap e q)) p := by
      have hfun : (fun q : GraphSpace n m H T => ∏ e, weightAt (z e) (G.edgeMap e q))
          = fun q => ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ m
              * exp (exponentSum (fun e => G.edgeMap e) z q) :=
        funext fun q => prod_weightAt_eq (fun e => G.edgeMap e) z q
      rw [hfun]
      exact (((poly1_exponentSum _ hφ z).1 p.1 p.2 hp).cexp).const_mul _
    exact Form.diffAt_mul (Form.diffAt_ofFun hW) fun K => (hQ K).1 p.1 p.2 hp
  rw [Graph.testForm_eq, Form.d_mul_of_closed _ hA.1 hPdiff hclosed, hA.2]
  rfl

/-- For a connected graph and a test form, the coefficients of `w_Γ[a]` are differentiable
where all Schwinger times are positive. So the differential in `Graph.u1b` is the differential
of differentiable coefficients. -/
theorem Graph.w_diffAt (G : Graph n m) (hG : G.Connected)
    {a : Form (Fin n → Space H T) (PosDir n H T)} (ha : IsTestData a)
    (z : Fin m → Fin H → ℂ) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    Form.DiffAt (G.w a z) t₀ :=
  diffAt_fibreIntegral (G.testForm_dominated hG ha z ht₀)

/-- **Statement U1 of `SPEC.md` for test data.** For a connected graph and a test form `a` on
the positions, `d_t w_Γ[a] = (-1)^((H+T) n) w_Γ[𝐝a]` where all Schwinger times are
positive. -/
theorem Graph.u1b (G : Graph n m) (H T : ℕ) : G.U1b H T := by
  intro hG a ha z t₀ ht₀
  have hd : ∀ x : Fin n → Space H T,
      Form.d (graphFrame n m H T) (G.testForm a z) (x, t₀)
        = G.testForm (Form.d (posFrame n H T) a) z (x, t₀) := fun x =>
    G.d_testForm z (p := (x, t₀))
      (fun I => ((ha.1 I).differentiable (by simp)).differentiableAt) ht₀
  rw [Graph.w, d_fibreIntegral (G.testForm_dominated hG ha z ht₀)]
  simp only [Graph.w, fibreIntegral, hd]

end HTProof

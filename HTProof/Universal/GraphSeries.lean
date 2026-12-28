module

public import HTProof.Universal.GraphConverge
public import HTProof.Universal.GraphPolynomial

/-!
# The series in the shifts as a functional on polynomials in `∂_z`

Layer U of `SPEC.md`, section 3.3; towards statement U7. No field appears here.

A formal series in the shifts `z_e^a` is the same as a linear functional on the polynomials in
the derivatives `∂ / ∂z_e^a`: the value on `R` is `R(∂_z)` of the series at `z = 0`. A
polynomial `R` in variables indexed by the pairs `(e, a)` gives the function `R(-y)` of the
positions and the times (`Graph.zPoly`), and the graph integrand times this function is
integrated as before:

* `Graph.omegaP`: `R(∂_z) ω_Γ(λ, z)`; for the product of the variables of a word it is
  `Graph.omegaD` (`Graph.omegaP_prod_X`);
* `Graph.faceDensityP`, `Graph.IP`: the density on a face and the integral `R(∂_z) I_Γ(λ; z)`;
* `Graph.integrableOn_faceDensityP`: for a connected Laman graph the density is absolutely
  integrable on each face, for every polynomial `R`;
* `Graph.Iz`: for a connected Laman graph, `R ↦ R(∂_z) I_Γ(λ; z)` as a linear map. At `z = 0`
  this is the formal series `I_Γ(λ; z)` of `SPEC.md`.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The function `R(-y)`: the polynomial `R` in the derivatives with respect to the shifts,
evaluated at the functions `-y_e^a`. -/
noncomputable def Graph.zPoly (G : Graph (n + 1) m) (R : MvPolynomial (Fin m × Fin H) ℂ)
    (p : GraphSpace n m H T) : ℂ :=
  MvPolynomial.eval (fun i => -yCoord i.2 (G.anchoredEdgeMap i.1 p)) R

/-- For the product of the variables of a word, `R(-y)` is the factor of the word. -/
theorem Graph.zPoly_prod_X (G : Graph (n + 1) m) (q : Fin k → Fin m × Fin H)
    (p : GraphSpace n m H T) :
    G.zPoly (∏ i, MvPolynomial.X (q i)) p = G.zFactor q p := by
  simp only [Graph.zPoly, map_prod, MvPolynomial.eval_X, Graph.zFactor]

theorem Graph.poly1_zPoly (G : Graph (n + 1) m) (R : MvPolynomial (Fin m × Fin H) ℂ) :
    Poly1 (posTimes m) (G.zPoly (T := T) R) := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : G.zPoly (T := T) (MvPolynomial.C a : MvPolynomial (Fin m × Fin H) ℂ)
        = fun _ => a := by
      funext p
      simp [Graph.zPoly]
    rw [h]
    exact Poly1.const a
  | add R R' hR hR' =>
    have h : G.zPoly (T := T) (R + R') = fun p => G.zPoly R p + G.zPoly R' p := by
      funext p
      simp [Graph.zPoly]
    rw [h]
    exact hR.add hR'
  | mul_X R i hR =>
    have h : G.zPoly (T := T) (R * MvPolynomial.X i)
        = fun p => G.zPoly R p * -yCoord i.2 (G.anchoredEdgeMap i.1 p) := by
      funext p
      simp [Graph.zPoly]
    rw [h]
    exact hR.mul (poly2_yCoord (G.anchoredEdgeMap i.1) i.1 (fun _ => rfl) i.2).1.neg

/-- `R(∂_z) ω_Γ(λ, z)`: the graph integrand times `R(-y)`, integrated over the positions. -/
noncomputable def Graph.omegaP (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (R : MvPolynomial (Fin m × Fin H) ℂ) :
    Form (Fin m → ℝ) (Fin m) :=
  fibreIntegral (fun p => G.zPoly R p • G.anchoredForm (T := T) lam z p)

theorem Graph.omegaP_prod_X (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) :
    G.omegaP T lam z (∏ i, MvPolynomial.X (q i)) = G.omegaD T lam z q := by
  rw [Graph.omegaP, Graph.omegaD]
  congr 1
  funext p
  rw [G.zPoly_prod_X]

theorem Graph.coeff_omegaP (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (R : MvPolynomial (Fin m × Fin H) ℂ) (t : Fin m → ℝ)
    (K : Finset (Fin m)) :
    Grassmann.coeff K (G.omegaP T lam z R t)
      = ∫ x : Fin n → Space H T, G.zPoly R (x, t)
          * (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm lam z (x, t)) := by
  rw [Graph.omegaP, fibreIntegral_eq_fibre]
  simp only [Form.fibre, map_smul]
  rw [Grassmann.coeff_integral]
  simp only [map_smul, smul_eq_mul, LinearMap.comp_apply]

/-- The integrand of a coefficient of `R(∂_z) ω_Γ` is integrable over the positions. -/
theorem Graph.integrable_insertP (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (R : MvPolynomial (Fin m × Fin H) ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Integrable (fun x : Fin n → Space H T =>
      G.zPoly R (x, t) * l (G.anchoredForm lam z (x, t))) volume := by
  have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG lam z).mul_poly1
    ((G.poly1_zPoly R).mul ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply l))
  refine (h.integrable_fibre (μ := volume) ht).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [G.anchoredForm_eq_smul, map_smul, smul_eq_mul]
  ring

theorem Graph.coeff_omegaP_add (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (R R' : MvPolynomial (Fin m × Fin H) ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (K : Finset (Fin m)) :
    Grassmann.coeff K (G.omegaP T lam z (R + R') t)
      = Grassmann.coeff K (G.omegaP T lam z R t)
        + Grassmann.coeff K (G.omegaP T lam z R' t) := by
  rw [G.coeff_omegaP, G.coeff_omegaP, G.coeff_omegaP,
    ← integral_add (G.integrable_insertP hG lam z _ R ht)
      (G.integrable_insertP hG lam z _ R' ht)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Graph.zPoly, map_add]
  ring

theorem Graph.coeff_omegaP_C_mul (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (a : ℂ) (R : MvPolynomial (Fin m × Fin H) ℂ) (t : Fin m → ℝ)
    (K : Finset (Fin m)) :
    Grassmann.coeff K (G.omegaP T lam z (MvPolynomial.C a * R) t)
      = a * Grassmann.coeff K (G.omegaP T lam z R t) := by
  rw [G.coeff_omegaP, G.coeff_omegaP, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Graph.zPoly, map_mul, MvPolynomial.eval_C]
  ring

/-- The density of `R(∂_z) ω_Γ(λ, z)` on the face of the edge `e₀`. -/
noncomputable def Graph.faceDensityP (G : Graph (n + 1) (m + 1)) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (R : MvPolynomial (Fin (m + 1) × Fin H) ℂ) (e₀ : Fin (m + 1)) (t' : Fin m → ℝ) : ℂ :=
  Grassmann.coeff Finset.univ (Grassmann.θ e₀ * G.omegaP T lam z R (faceTimes e₀ t'))

theorem Graph.faceDensityP_prod_X (G : Graph (n + 1) (m + 1)) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) (e₀ : Fin (m + 1)) :
    G.faceDensityP T lam z (∏ i, MvPolynomial.X (q i)) e₀ = G.faceDensity T lam z q e₀ := by
  funext t'
  rw [Graph.faceDensityP, Graph.faceDensity, G.omegaP_prod_X]

theorem Graph.faceDensityP_add (G : Graph (n + 1) (m + 1)) (T : ℕ) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (R R' : MvPolynomial (Fin (m + 1) × Fin H) ℂ) (e₀ : Fin (m + 1)) {t' : Fin m → ℝ}
    (ht' : t' ∈ timeCube m) :
    G.faceDensityP T lam z (R + R') e₀ t'
      = G.faceDensityP T lam z R e₀ t' + G.faceDensityP T lam z R' e₀ t' := by
  simp only [Graph.faceDensityP, Grassmann.coeff_univ_θ_mul_eq]
  rw [G.coeff_omegaP_add T hG lam z R R' (faceTimes_pos e₀ ht')]
  ring

theorem Graph.faceDensityP_C_mul (G : Graph (n + 1) (m + 1)) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ) (a : ℂ)
    (R : MvPolynomial (Fin (m + 1) × Fin H) ℂ) (e₀ : Fin (m + 1)) (t' : Fin m → ℝ) :
    G.faceDensityP T lam z (MvPolynomial.C a * R) e₀ t'
      = a * G.faceDensityP T lam z R e₀ t' := by
  simp only [Graph.faceDensityP, Grassmann.coeff_univ_θ_mul_eq]
  rw [G.coeff_omegaP_C_mul]
  ring

/-- **Statement U6 of `SPEC.md` for every polynomial in `∂_z`.** For a connected Laman graph,
the density of `R(∂_z) ω_Γ(λ, z)` is absolutely integrable on each face. -/
theorem Graph.integrableOn_faceDensityP (G : Graph (n + 1) (m + 1)) (hG : G.Connected)
    (hL : G.Laman H T) (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (R : MvPolynomial (Fin (m + 1) × Fin H) ℂ) (e₀ : Fin (m + 1)) :
    IntegrableOn (G.faceDensityP T lam z R e₀) (timeCube m) volume := by
  -- the statement for `R` times the variables of any word
  have key : ∀ R : MvPolynomial (Fin (m + 1) × Fin H) ℂ,
      ∀ (k : ℕ) (q : Fin k → Fin (m + 1) × Fin H),
        IntegrableOn (G.faceDensityP T lam z (R * ∏ i, MvPolynomial.X (q i)) e₀)
          (timeCube m) volume := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      intro k q
      have h : IntegrableOn (fun t' => a * G.faceDensity T lam z q e₀ t') (timeCube m)
          volume := (G.u6 (T := T) hG hL lam z q e₀).const_mul a
      refine h.congr_fun (fun t' _ => ?_) measurableSet_timeCube
      simp only
      rw [G.faceDensityP_C_mul, G.faceDensityP_prod_X]
    | add R R' hR hR' =>
      intro k q
      refine ((hR k q).add (hR' k q)).congr_fun (fun t' ht' => ?_) measurableSet_timeCube
      simp only [Pi.add_apply]
      rw [add_mul, G.faceDensityP_add T hG lam z _ _ e₀ ht']
    | mul_X R i hR =>
      intro k q
      have h := hR (k + 1) (Fin.cons i q)
      have hprod : R * MvPolynomial.X i * ∏ j, MvPolynomial.X (q j)
          = R * ∏ j : Fin (k + 1), MvPolynomial.X
            ((Fin.cons i q : Fin (k + 1) → Fin (m + 1) × Fin H) j) := by
        rw [Fin.prod_univ_succ, mul_assoc]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hprod]
      exact h
  have h := key R 0 Fin.elim0
  simpa using h

/-- `R(∂_z) I_Γ(λ; z)`: the sum over the faces of the integrals of the densities. -/
noncomputable def Graph.IP (G : Graph (n + 1) (m + 1)) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (R : MvPolynomial (Fin (m + 1) × Fin H) ℂ) : ℂ :=
  ∑ e₀ : Fin (m + 1), ∫ t' in timeCube m, G.faceDensityP T lam z R e₀ t'

theorem Graph.IP_prod_X (G : Graph (n + 1) (m + 1)) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin (m + 1) → Fin H → ℂ) (q : Fin k → Fin (m + 1) × Fin H) :
    G.IP T lam z (∏ i, MvPolynomial.X (q i)) = G.I T lam z q := by
  rw [Graph.IP, Graph.I]
  exact Finset.sum_congr rfl fun e₀ _ => by rw [G.faceDensityP_prod_X]

/-- **The formal series `I_Γ(λ; z)` in the shifts**, for a connected Laman graph: the linear
functional `R ↦ R(∂_z) I_Γ(λ; z)` on the polynomials in the derivatives. `SPEC.md` takes it
at `z = 0`. -/
noncomputable def Graph.Iz (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (hL : G.Laman H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ) :
    MvPolynomial (Fin (m + 1) × Fin H) ℂ →ₗ[ℂ] ℂ where
  toFun R := G.IP T lam z R
  map_add' R R' := by
    simp only [Graph.IP]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₀ _ => ?_
    rw [← integral_add (G.integrableOn_faceDensityP hG hL lam z R e₀)
      (G.integrableOn_faceDensityP hG hL lam z R' e₀)]
    exact setIntegral_congr_fun measurableSet_timeCube
      fun t' ht' => G.faceDensityP_add T hG lam z R R' e₀ ht'
  map_smul' a R := by
    simp only [Graph.IP, RingHom.id_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_timeCube
      fun t' _ => G.faceDensityP_C_mul T lam z a R e₀ t'

theorem Graph.Iz_prod_X (G : Graph (n + 1) (m + 1)) (hG : G.Connected) (hL : G.Laman H T)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) :
    G.Iz hG hL lam z (∏ i, MvPolynomial.X (q i)) = G.I T lam z q :=
  G.IP_prod_X T lam z q

end HTProof

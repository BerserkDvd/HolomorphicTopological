module

public import HTProof.Universal.GraphAnchor
public import HTProof.Universal.GraphSymmetry
public import HTProof.Universal.GraphShift

/-!
# The coefficients of the series in the shifts

Layer U of `SPEC.md`, section 3.2. No field appears here.

In `SPEC.md` the shifts `z_e` are formal, and `f(x + z)` is by definition the series
`∑_n ∏_a (z^a)^(n_a) / n_a! ∂^n f(x)` in the holomorphic derivatives. A holomorphic derivative
`∂ / ∂x^a` of the propagator along an edge `e` multiplies it by `-y_e^a`: only the factor
`exp(-x · y)` depends on the holomorphic coordinates. So the coefficient of a monomial in the
shifts is the graph integrand times a product of functions `-y_e^a`, and no analysis in `z` is
needed to define it.

A word `q : Fin k → Fin m × Fin H` lists `k` pairs of an edge and a holomorphic direction.

* `Graph.zFactor`: the product of the `-y_e^a` over the word.
* `Graph.omegaD`: `∂_z^q ω_Γ(λ, z)`, the integral over the positions of the graph integrand
  times `Graph.zFactor`. At `z = 0` it is `∏ n_(e,a)!` times the coefficient of the monomial
  `∏_i z_(q i)` of the formal series `ω_Γ(λ, z)`, where `n_(e,a)` counts the occurrences of
  `(e, a)` in the word. For the empty word it is `ω_Γ(λ, z)` (`Graph.omegaD_nil`).
* `Graph.omegaD_permEdges`, `Graph.omegaD_permVertices_all`: statement U4(a) for these
  coefficients.
* `Graph.continuousAt_coeff_omegaD`: the coefficients are continuous in the Schwinger times.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ}

/-- The factor which the derivatives with respect to the shifts `z_(q 0)`, …, `z_(q (k-1))`
bring down: the product of the functions `-y_e^a` over the word `q`. -/
noncomputable def Graph.zFactor (G : Graph (n + 1) m) (q : Fin k → Fin m × Fin H)
    (p : GraphSpace n m H T) : ℂ :=
  ∏ i, -yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p)

/-- The factor does not depend on the order of the derivatives. -/
theorem Graph.zFactor_perm (G : Graph (n + 1) m) {k k' : ℕ} {q : Fin k → Fin m × Fin H}
    {q' : Fin k' → Fin m × Fin H} (hq : (List.ofFn q).Perm (List.ofFn q'))
    (p : GraphSpace n m H T) : G.zFactor q p = G.zFactor q' p := by
  have h {k : ℕ} (q : Fin k → Fin m × Fin H) : G.zFactor q p =
      ((List.ofFn q).map fun x => -yCoord x.2 (G.anchoredEdgeMap x.1 p)).prod := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [h, h, (hq.map _).prod_eq]

/-- The derivative `∂_z^q ω_Γ(λ, z)` along the word `q`: the graph integrand times
`Graph.zFactor`, integrated over the positions. -/
noncomputable def Graph.omegaD (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) : Form (Fin m → ℝ) (Fin m) :=
  fibreIntegral (fun p => G.zFactor q p • G.anchoredForm (T := T) lam z p)

theorem Graph.omegaD_apply (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) (t : Fin m → ℝ) :
    G.omegaD T lam z q t = Grassmann.integral volume fun x : Fin n → Space H T =>
      G.zFactor q (x, t) • fibreMap n m H T (G.anchoredForm lam z (x, t)) := by
  rw [Graph.omegaD, fibreIntegral_eq_fibre]
  simp only [Form.fibre, map_smul]

theorem Graph.coeff_omegaD (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) (t : Fin m → ℝ) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.omegaD T lam z q t)
      = ∫ x : Fin n → Space H T, G.zFactor q (x, t)
          * (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm lam z (x, t)) := by
  rw [G.omegaD_apply, Grassmann.coeff_integral]
  simp only [map_smul, smul_eq_mul, LinearMap.comp_apply]

/-- For the empty word, `∂_z^q ω_Γ` is `ω_Γ`. -/
theorem Graph.omegaD_nil (G : Graph (n + 1) m) (T : ℕ) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin 0 → Fin m × Fin H) :
    G.omegaD T lam z q = G.omega T lam z := by
  rw [Graph.omegaD, Graph.omega]
  congr 1
  funext p
  rw [Graph.zFactor, Finset.univ_eq_empty, Finset.prod_empty, one_smul]

theorem Graph.poly1_zFactor (G : Graph (n + 1) m) (q : Fin k → Fin m × Fin H) :
    Poly1 (posTimes m) (G.zFactor (T := T) q) :=
  Poly1.finset_prod Finset.univ (fun i p => -yCoord (q i).2 (G.anchoredEdgeMap (q i).1 p))
    fun i _ => (poly2_yCoord (G.anchoredEdgeMap (q i).1) (q i).1 (fun _ => rfl) (q i).2).1.neg

/-- For a connected graph, a constant linear functional of the graph integrand times the factor
of a word has a Gaussian bound in the positions. -/
theorem Graph.gauss1_insert (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (q : Fin k → Fin m × Fin H) :
    Gauss1 (posTimes m)
      (fun p : GraphSpace n m H T => G.zFactor q p * l (G.anchoredForm lam z p)) := by
  have h := (G.gauss1_anchoredWeight (H := H) (T := T) hG lam z).mul_poly1
    ((G.poly1_zFactor q).mul ((G.polyCoeff_anchoredForms (H := H) (T := T)).linear_apply l))
  have hfun : (fun p : GraphSpace n m H T => G.zFactor q p * l (G.anchoredForm lam z p))
      = fun p => G.anchoredWeight lam z p * (G.zFactor q p * l (G.anchoredForms p)) := by
    funext p
    rw [G.anchoredForm_eq_smul, map_smul, smul_eq_mul]
    ring
  rw [hfun]
  exact h

/-- For a connected graph, the coefficients of `∂_z^q ω_Γ` are continuous where all Schwinger
times are positive. -/
theorem Graph.continuousAt_coeff_omegaD (G : Graph (n + 1) m) (hG : G.Connected) (T : ℕ)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    (K : Finset (Fin m)) {t₀ : Fin m → ℝ} (ht₀ : ∀ e, 0 < t₀ e) :
    ContinuousAt (fun t => Grassmann.coeff K (G.omegaD T lam z q t)) t₀ := by
  have hg := G.gauss1_insert hG lam z (Grassmann.coeff K ∘ₗ fibreMap n m H T) q
  have hd := (hg.fibreDominated (μ := volume) isOpen_posTimes ht₀).hasFDerivAt_integral
  have hfun : (fun t => Grassmann.coeff K (G.omegaD T lam z q t))
      = fun t => ∫ x : Fin n → Space H T, (fun p : GraphSpace n m H T => G.zFactor q p
          * (Grassmann.coeff K ∘ₗ fibreMap n m H T) (G.anchoredForm lam z p)) (x, t) := by
    funext t
    exact G.coeff_omegaD T lam z q t K
  rw [hfun]
  exact hd.continuousAt

/-- The factor of a word for the graph with its edges reordered. -/
theorem Graph.zFactor_permEdges (G : Graph (n + 1) m) (σ : Equiv.Perm (Fin m))
    (q : Fin k → Fin m × Fin H) (x : Fin n → Space H T) (t : Fin m → ℝ) :
    (G.permEdges σ).zFactor q ((x, t) : GraphSpace n m H T)
      = G.zFactor (Prod.map σ id ∘ q) (x, fun e => t (σ.symm e)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [G.permEdges_anchoredEdgeMap]
  rfl

/-- The factor of a word after the exchange of a vertex with the last one. -/
theorem Graph.zFactor_swapLast (G : Graph (n + 1) m) (u : Fin n) (q : Fin k → Fin m × Fin H)
    (p : GraphSpace n m H T) :
    (G.permVertices (swapLast u)).zFactor q (shearG u p) = G.zFactor q p := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := DFunLike.congr_fun (G.anchoredEdgeMap_swapLast (H := H) (T := T) u (q i).1) p
  rw [ContinuousLinearMap.comp_apply] at h
  rw [h]

/-- The factor of a word after a renaming of the vertices other than the last. -/
theorem Graph.zFactor_permVertices (G : Graph (n + 1) m) (τ : Equiv.Perm (Fin n))
    (q : Fin k → Fin m × Fin H) (p : GraphSpace n m H T) :
    (G.permVertices (extendLast τ)).zFactor q p = G.zFactor q (permPos τ p) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [G.permVertices_anchoredEdgeMap τ]
  rfl

/-- **Statement U4(a) of `SPEC.md` for the coefficients in the shifts, permutation of the
edges.** The word is transported by the permutation. -/
theorem Graph.omegaD_permEdges (G : Graph (n + 1) m) (T : ℕ) (hG : G.Connected)
    (σ : Equiv.Perm (Fin m)) (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permEdges σ).omegaD T lam (z ∘ σ) q t
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel σ
            (G.omegaD T lam z (Prod.map σ id ∘ q) fun e => t (σ.symm e)) := by
  have ht' : ∀ e, 0 < t (σ.symm e) := fun e => ht _
  have hint : ∀ K, Integrable (fun x : Fin n → Space H T => Grassmann.coeff K
      (G.zFactor (Prod.map σ id ∘ q) (x, fun e => t (σ.symm e))
        • fibreMap n m H T (G.anchoredForm lam z (x, fun e => t (σ.symm e))))) volume := by
    intro K
    have h := (G.gauss1_insert hG lam z (Grassmann.coeff K ∘ₗ fibreMap n m H T)
      (Prod.map σ id ∘ q)).integrable_fibre (μ := volume) ht'
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_smul, smul_eq_mul, LinearMap.comp_apply]
  have hlin := Grassmann.integral_linear volume (Grassmann.relabel (⇑σ)).toLinearMap
    (fun x : Fin n → Space H T => G.zFactor (Prod.map σ id ∘ q) (x, fun e => t (σ.symm e))
      • fibreMap n m H T (G.anchoredForm lam z (x, fun e => t (σ.symm e)))) hint
  simp only [AlgHom.toLinearMap_apply] at hlin
  rw [Graph.omegaD_apply, Graph.omegaD_apply, ← hlin, ← Grassmann.integral_const_smul]
  congr 1
  funext x
  rw [G.zFactor_permEdges, G.fibreMap_anchoredForm_permEdges σ lam z ht x, map_smul]
  exact smul_comm _ _ _

/-- Exchange of a vertex with the last one, for the coefficients in the shifts. -/
theorem Graph.omegaD_swapLast (G : Graph (n + 1) m) (T : ℕ) (u : Fin n)
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permVertices (swapLast u)).omegaD T (permLam (swapLast u) lam) z q t
      = (-1 : ℂ) ^ (H + T) • G.omegaD T lam z q t := by
  have hdet : |LinearMap.det ((shearPosEquiv (H := H) (T := T) u :
      (Fin n → Space H T) ≃ₗ[ℝ] (Fin n → Space H T)) :
      (Fin n → Space H T) →ₗ[ℝ] (Fin n → Space H T))| = 1 :=
    abs_det_of_involutive (shearPos u) (shearPos_shearPos u)
  have h3 : (fun x : Fin n → Space H T =>
        G.zFactor q (x, t) • fibreMap n m H T (G.anchoredForm lam z (x, t)))
      = fun x => (-1 : ℂ) ^ (H + T)
          • ((G.permVertices (swapLast u)).zFactor q (shearPosEquiv u x, t)
            • fibreMap n m H T
              ((G.permVertices (swapLast u)).anchoredForm (permLam (swapLast u) lam) z
                (shearPosEquiv u x, t))) := by
    funext x
    rw [G.anchoredForm_swapLast u lam z (p := (x, t)) ht, fibreMap_shearSubst,
      ← G.zFactor_swapLast u q (x, t)]
    exact smul_comm _ _ _
  have hkey : G.omegaD T lam z q t = (-1 : ℂ) ^ (H + T)
      • (G.permVertices (swapLast u)).omegaD T (permLam (swapLast u) lam) z q t := by
    rw [G.omegaD_apply, h3, Grassmann.integral_const_smul,
      Grassmann.integral_comp_linearEquiv volume (shearPosEquiv u) hdet
        (fun y : Fin n → Space H T => (G.permVertices (swapLast u)).zFactor q (y, t)
          • fibreMap n m H T
            ((G.permVertices (swapLast u)).anchoredForm (permLam (swapLast u) lam) z (y, t))),
      Graph.omegaD_apply]
  rw [hkey, smul_smul, ← mul_pow]
  simp

/-- Renaming of the vertices other than the last, for the coefficients in the shifts. -/
theorem Graph.omegaD_permVertices (G : Graph (n + 1) m) (T : ℕ) (τ : Equiv.Perm (Fin n))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    (G.permVertices (extendLast τ)).omegaD T (fun v => lam (τ.symm v)) z q t
      = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T) • G.omegaD T lam z q t := by
  rw [Graph.omegaD_apply, Graph.omegaD_apply, ← Grassmann.integral_const_smul,
    ← integral_comp_perm τ (fun y : Fin n → Space H T =>
      (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • (G.zFactor q (y, t) • fibreMap n m H T (G.anchoredForm lam z (y, t))))]
  congr 1
  funext x
  rw [G.zFactor_permVertices τ q, G.fibreMap_anchoredForm_permVertices τ lam z ht x]
  exact smul_comm _ _ _

/-- **Statement U4(a) of `SPEC.md` for the coefficients in the shifts, permutation of the
vertices.** A permutation `π` of the vertices, with their momenta, multiplies `∂_z^q ω_Γ` by
`sign(π)^(H+T)`. -/
theorem Graph.omegaD_permVertices_all (T : ℕ) (z : Fin m → Fin H → ℂ)
    (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (π : Equiv.Perm (Fin (n + 1))) :
    ∀ (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ),
      (G.permVertices π).omegaD T (permLam π lam) z q t
        = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) ^ (H + T) • G.omegaD T lam z q t := by
  have hswap : ∀ x y : Fin (n + 1), x ≠ y →
      ∀ (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ),
        (G.permVertices (Equiv.swap x y)).omegaD T (permLam (Equiv.swap x y) lam) z q t
          = (-1 : ℂ) ^ (H + T) • G.omegaD T lam z q t := by
    intro x y
    refine Fin.lastCases ?_ (fun a => ?_) x
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · intro h
        exact absurd rfl h
      · intro _ G lam
        rw [Equiv.swap_comm]
        exact G.omegaD_swapLast T b lam z q ht
    · refine Fin.lastCases ?_ (fun b => ?_) y
      · intro _ G lam
        exact G.omegaD_swapLast T a lam z q ht
      · intro hab G lam
        have hab' : a ≠ b := fun h => hab (by rw [h])
        rw [swap_castSucc_eq, permLam_extendLast,
          G.omegaD_permVertices T (Equiv.swap a b) lam z q ht, Equiv.Perm.sign_swap hab']
        simp
  refine Equiv.Perm.swap_induction_on π ?_ ?_
  · intro G lam
    rw [Graph.permVertices_one, permLam_one, Equiv.Perm.sign_one]
    simp
  · intro f x y hxy ih G lam
    rw [Graph.permVertices_mul, permLam_mul, hswap x y hxy, ih, smul_smul,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ← mul_pow]
    congr 2
    simp

end HTProof

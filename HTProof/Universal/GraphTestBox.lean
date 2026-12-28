module

public import HTProof.Universal.GraphTestCount
public import HTProof.Universal.GraphLaman
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The integral of test data on the cube of Schwinger times

Layer U of `SPEC.md`, section 3.3; a step towards statement U8(a,b). No field appears here.

* `Graph.anchoredForm_permEdges`: the graph integrand of the graph with its edges reordered.
* `Graph.coeff_univ_wA_permEdges`: the coefficient of all the `dt` of the integral of test data
  for the graph with its edges reordered by `σ` is `sign(σ)^(H+T+1)` times that of the graph at
  the reordered times, with the word transported.
* `Graph.cube_bound_wA`: if `τ(Γ[S]) ≥ 0` for every set `S` of at least two vertices, then for
  test data with an envelope along auxiliary edges and all Schwinger times in `(0, 1]`, the
  coefficient of all the `dt`, multiplied by all the times, is at most a constant times the
  square root of each time.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m mA H T k : ℕ}

/-- Before the integration over the positions: the integrand of the graph with its edges
reordered by `σ` is `sign(σ)^(H+T)` times the integrand of the graph at the reordered times,
with the differentials of the times relabelled. -/
theorem Graph.anchoredForm_permEdges (G : Graph (n + 1) m) (σ : Equiv.Perm (Fin m))
    (lam : Fin n → Fin H → ℂ) (z : Fin m → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (x : Fin n → Space H T) :
    (G.permEdges σ).anchoredForm lam (z ∘ σ) (x, t)
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T)
        • Grassmann.relabel (permDir σ) (G.anchoredForm lam z (permTimes σ (x, t))) := by
  have hprod := prod_propagatorAlong_perm (fun e => G.anchoredEdgeMap (H := H) (T := T) e)
    (fun e q => rfl) z σ (p := (x, t)) ht
  have hmaps : (fun e => propagatorAlong (graphFrame n m H T)
        ((G.permEdges σ).anchoredEdgeMap e) ((z ∘ σ) e))
      = fun e => propagatorAlong (graphFrame n m H T)
        ((G.anchoredEdgeMap (σ e)).comp (permTimes σ)) (z (σ e)) := by
    funext e
    rw [G.permEdges_anchoredEdgeMap σ e]
    rfl
  simp only [Graph.anchoredForm, Pi.mul_apply, Form.ofFun]
  rw [hmaps, hprod, mul_smul_comm, map_mul, AlgHom.commutes]
  rfl

/-- The coefficient of a set of `dt` of the integral of test data, before the expansion in the
coefficients of the test form. -/
theorem Graph.coeff_wA_eq_integral (G : Graph (n + 1) m)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H)
    (t : Fin m → ℝ) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.wA a q t)
      = ∫ x : Fin n → Space H T, G.zFactor q (x, t)
          * Grassmann.coeff K (fibreMap n m H T (posEmbed (a x) * G.anchoredForm 0 0 (x, t))) := by
  have happ : G.wA a q t = Grassmann.integral volume fun x : Fin n → Space H T =>
      G.zFactor q (x, t) • fibreMap n m H T (posEmbed (a x) * G.anchoredForm 0 0 (x, t)) := by
    rw [Graph.wA, fibreIntegral_eq_fibre]
    simp only [Form.fibre, map_smul]
  rw [happ, Grassmann.coeff_integral]
  simp only [map_smul, smul_eq_mul]

/-- **The coefficient of all the `dt`, for the graph with its edges reordered.** -/
theorem Graph.coeff_univ_wA_permEdges (G : Graph (n + 1) m) (σ : Equiv.Perm (Fin m))
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin m × Fin H)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    Grassmann.coeff Finset.univ ((G.permEdges σ).wA a q t)
      = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) ^ (H + T + 1)
        * Grassmann.coeff Finset.univ
          (G.wA a (Prod.map σ id ∘ q) fun e => t (σ.symm e)) := by
  rw [Graph.coeff_wA_eq_integral, Graph.coeff_wA_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hform := G.anchoredForm_permEdges σ (0 : Fin n → Fin H → ℂ) (0 : Fin m → Fin H → ℂ) ht x
  have hz : (0 : Fin m → Fin H → ℂ) ∘ σ = 0 := rfl
  rw [hz] at hform
  simp only
  rw [G.zFactor_permEdges, hform, mul_smul_comm, ← relabel_permDir_posEmbed σ (a x), ← map_mul,
    map_smul, fibreMap_relabel_permDir, map_smul, Grassmann.coeff_univ_relabel_perm,
    permTimes_apply, relabel_permDir_posEmbed]
  simp only [smul_eq_mul]
  ring

/-- The graph with its own edges reordered, and the same auxiliary edges, is connected if the
original one is. -/
theorem Graph.Connected.permEdges_append {N : ℕ} {G : Graph N m} {A : Graph N mA}
    (h : (G.append A).Connected) (σ : Equiv.Perm (Fin m)) :
    ((G.permEdges σ).append A).Connected := by
  intro v w
  refine Relation.ReflTransGen.mono ?_ v w (h v w)
  rintro a' b' ⟨e, he⟩
  revert he
  refine Fin.addCases (fun i => ?_) (fun j => ?_) e
  · intro he
    refine ⟨Fin.castAdd mA (σ.symm i), ?_⟩
    simpa [Graph.append_src_left, Graph.append_tgt_left, Graph.permEdges] using he
  · intro he
    refine ⟨Fin.natAdd m j, ?_⟩
    simpa [Graph.append_src_right, Graph.append_tgt_right] using he

/-- **The bound on the cube of Schwinger times, for test data.** -/
theorem Graph.cube_bound_wA (G : Graph (n + 1) (m + 1)) (A : Graph (n + 1) mA)
    (hGA : (G.append A).Connected) {τ : Fin mA → ℝ} (hτ : ∀ b, 0 < τ b)
    {a : Form (Fin n → Space H T) (PosDir n H T)}
    (ha : ∀ I, Enveloped (fun x : Fin n → Space H T => Real.exp (-A.quad x τ))
      (Form.coeff I a))
    (hL : ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card → 0 ≤ G.tau H T S)
    (q : Fin k → Fin (m + 1) × Fin H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin (m + 1) → ℝ, (∀ e, 0 < t e) → (∀ e, t e ≤ 1) →
      ∀ e₁ : Fin (m + 1),
        ‖Grassmann.coeff Finset.univ (G.wA a q t)‖ * ∏ e, t e ≤ C * Real.sqrt (t e₁) := by
  classical
  choose Cs hCs0 hCs using fun σ : Equiv.Perm (Fin (m + 1)) =>
    (G.permEdges σ).sector_bound_wA A (hGA.permEdges_append σ) hτ ha
      (fun N hN1 hNm => G.rank_permEdges_of_tau_nonneg hL σ N hN1 hNm)
      (Prod.map σ.symm id ∘ q)
  refine ⟨∑ σ, Cs σ, Finset.sum_nonneg fun σ _ => hCs0 σ, fun t ht ht1 e₁ => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (m + 1)), Monotone (t ∘ σ) :=
    ⟨Tuple.sort t, Tuple.monotone_sort t⟩
  have h := hCs σ (t ∘ σ) (fun e => ht _) hσ (ht1 _)
  have hcov := G.coeff_univ_wA_permEdges σ a (Prod.map σ.symm id ∘ q) (t := t ∘ σ)
    (fun e => ht _)
  have hq : Prod.map σ id ∘ (Prod.map σ.symm id ∘ q) = q := by
    funext i
    simp [Prod.map]
  have ht' : (fun e => (t ∘ σ) (σ.symm e)) = t := by
    funext e
    simp
  rw [hq, ht'] at hcov
  have hsign : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have hnorm : ‖Grassmann.coeff Finset.univ
        ((G.permEdges σ).wA a (Prod.map σ.symm id ∘ q) (t ∘ σ))‖
      = ‖Grassmann.coeff Finset.univ (G.wA a q t)‖ := by
    rw [hcov, norm_mul, norm_pow, hsign, one_pow, one_mul]
  have hprod : ∏ e, (t ∘ σ) e = ∏ e, t e := Equiv.prod_comp σ t
  rw [hnorm, hprod] at h
  refine h.trans ?_
  have h0 : (t ∘ σ) 0 ≤ t e₁ := by
    have h1 := hσ (Fin.zero_le (σ.symm e₁))
    simpa using h1
  calc Cs σ * Real.sqrt ((t ∘ σ) 0) ≤ Cs σ * Real.sqrt (t e₁) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h0) (hCs0 σ)
    _ ≤ (∑ σ, Cs σ) * Real.sqrt (t e₁) :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := Cs) (fun σ _ => hCs0 σ) (Finset.mem_univ σ))
          (Real.sqrt_nonneg _)

end HTProof

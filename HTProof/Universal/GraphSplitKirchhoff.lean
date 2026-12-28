module

public import HTProof.Universal.GraphSplit
public import HTProof.Analysis.Perturbation

/-!
# Kirchhoff's equations when the resistances of an induced subgraph tend to zero

Layer U of `SPEC.md`, section 3.3; towards statement U7. No field appears here.

The current through an edge for a potential `b` is the difference of `b` along the edge
divided by the Schwinger time (`Graph.current`). For a splitting of the graph, let the times of
the inner edges be `ε² u` and those of the outer edges `τ`, and let `b_ε` solve Kirchhoff's
equations with sources `ℓ`. `Graph.Split.tendsto_current`: as `ε → 0`,

* the currents through the outer edges tend to the currents of the quotient graph with the
  sources `ℓ` at the outer vertices;
* the currents through the inner edges tend to the currents of the induced graph whose sources
  are `ℓ` at the inner vertices minus the limiting currents which leave them through the outer
  edges.

The second statement is the origin of the substitution `λ + ∂` of statement U7: a current
through an outer edge is what the derivative with respect to its shift gives.
-/

@[expose] public section

namespace HTProof

open Filter Topology

variable {n M s r a b : ℕ}

/-- The current through an edge: the difference of the potential along the edge, divided by
the Schwinger time. -/
noncomputable def Graph.current (G : Graph (n + 1) M) (t : Fin M → ℝ) (p : Fin n → ℂ)
    (e : Fin M) : ℂ :=
  (∑ w, (G.incidence e w : ℂ) * p w) / (t e : ℂ)

theorem Graph.kirchhoff_eq_sum_current (G : Graph (n + 1) M) (t : Fin M → ℝ) (p : Fin n → ℂ)
    (v : Fin n) :
    G.kirchhoff t p v = ∑ e, (G.incidence e v : ℂ) * G.current t p e := rfl

theorem Graph.current_add (G : Graph (n + 1) M) (t : Fin M → ℝ) (p p' : Fin n → ℂ)
    (e : Fin M) : G.current t (p + p') e = G.current t p e + G.current t p' e := by
  simp only [Graph.current, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

theorem Graph.current_smul (G : Graph (n + 1) M) (t : Fin M → ℝ) (c : ℂ) (p : Fin n → ℂ)
    (e : Fin M) : G.current t (c • p) e = c * G.current t p e := by
  have h : ∑ w, (G.incidence e w : ℂ) * (c • p) w = c * ∑ w, (G.incidence e w : ℂ) * p w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
  rw [Graph.current, h, mul_div_assoc]
  rfl

theorem Graph.current_zero (G : Graph (n + 1) M) (t : Fin M → ℝ) (e : Fin M) :
    G.current t 0 e = 0 := by
  simp [Graph.current]

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)

/-- A function on the vertices is given by its values at the inner and at the outer
vertices. -/
theorem merge_eq {A : Type*} (f : Fin n → A) :
    S.merge (fun i => f (S.vin i)) (fun j => f (S.vout j)) = f := by
  funext v
  rw [merge]
  rcases hv : S.vert v with i | j
  · have h : S.vin i = v := by rw [vin, ← hv, Equiv.symm_apply_apply]
    simp [h]
  · have h : S.vout j = v := by rw [vout, ← hv, Equiv.symm_apply_apply]
    simp [h]

/-- The current through an inner edge, for inner potentials scaled by `ε²` and inner times
scaled by `ε²`, is the current of the induced graph. -/
theorem current_ein (u : Fin a → ℝ) (τ : Fin b → ℝ) {ε : ℝ} (hε : ε ≠ 0) (ψ : Fin s → ℂ)
    (φ : Fin r → ℂ) (i : Fin a) :
    G.current (S.mergeT (fun i => ε ^ 2 * u i) τ)
        (S.merge (fun i => ((ε ^ 2 : ℝ) : ℂ) * ψ i) φ) (S.ein i)
      = S.inner.current u ψ i := by
  have hnum : ∑ w, (G.incidence (S.ein i) w : ℂ)
        * S.merge (fun i => ((ε ^ 2 : ℝ) : ℂ) * ψ i) φ w
      = ((ε ^ 2 : ℝ) : ℂ) * ∑ i', (S.inner.incidence i i' : ℂ) * ψ i' := by
    rw [S.sum_vert]
    simp only [merge_vin, merge_vout, incidence_ein_vin, incidence_ein_vout,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have hε2 : ((ε ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 hε
  rw [Graph.current, hnum, mergeT_ein, Graph.current]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast pow_ne_zero 2 hε)]

/-- The current through an outer edge: the current of the quotient graph plus `ε²` times the
contribution of the inner potentials. -/
theorem current_eout (u : Fin a → ℝ) (τ : Fin b → ℝ) (ε : ℝ) (ψ : Fin s → ℂ)
    (φ : Fin r → ℂ) (j : Fin b) :
    G.current (S.mergeT (fun i => ε ^ 2 * u i) τ)
        (S.merge (fun i => ((ε ^ 2 : ℝ) : ℂ) * ψ i) φ) (S.eout j)
      = S.outer.current τ φ j + ((ε ^ 2 : ℝ) : ℂ)
        * ((∑ i', (G.incidence (S.eout j) (S.vin i') : ℂ) * ψ i') / (τ j : ℂ)) := by
  have hnum : ∑ w, (G.incidence (S.eout j) w : ℂ)
        * S.merge (fun i => ((ε ^ 2 : ℝ) : ℂ) * ψ i) φ w
      = ((ε ^ 2 : ℝ) : ℂ) * (∑ i', (G.incidence (S.eout j) (S.vin i') : ℂ) * ψ i')
        + ∑ j', (S.outer.incidence j j' : ℂ) * φ j' := by
    rw [S.sum_vert]
    simp only [merge_vin, merge_vout, incidence_eout_vout]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i' _ => by ring
  rw [Graph.current, hnum, mergeT_eout, Graph.current, add_div, mul_div_assoc, add_comm]

/-- The part of Kirchhoff's operator which does not depend on `ε`, in the potentials of the
inner vertices divided by `ε²` and those of the outer vertices. -/
noncomputable def kirchhoff0 (u : Fin a → ℝ) (τ : Fin b → ℝ) :
    (Fin s → ℂ) × (Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun X v := ∑ i, (G.incidence (S.ein i) v : ℂ) * S.inner.current u X.1 i
    + ∑ j, (G.incidence (S.eout j) v : ℂ) * S.outer.current τ X.2 j
  map_add' X Y := by
    funext v
    simp only [Prod.fst_add, Prod.snd_add, Graph.current_add, mul_add, Finset.sum_add_distrib,
      Pi.add_apply]
    ring
  map_smul' c X := by
    funext v
    simp only [Prod.smul_fst, Prod.smul_snd, Graph.current_smul, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- The part of Kirchhoff's operator which is multiplied by `ε²`. -/
noncomputable def kirchhoff1 (τ : Fin b → ℝ) :
    (Fin s → ℂ) × (Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun X v := ∑ j, (G.incidence (S.eout j) v : ℂ)
    * ((∑ i', (G.incidence (S.eout j) (S.vin i') : ℂ) * X.1 i') / (τ j : ℂ))
  map_add' X Y := by
    funext v
    simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c X := by
    funext v
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : ∑ i', (G.incidence (S.eout j) (S.vin i') : ℂ) * (c * X.1 i')
        = c * ∑ i', (G.incidence (S.eout j) (S.vin i') : ℂ) * X.1 i' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by ring
    rw [h]
    ring

/-- Kirchhoff's operator of the graph in the scaled potentials. -/
theorem kirchhoff_merge (u : Fin a → ℝ) (τ : Fin b → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (X : (Fin s → ℂ) × (Fin r → ℂ)) :
    G.kirchhoff (S.mergeT (fun i => ε ^ 2 * u i) τ)
        (S.merge (fun i => ((ε ^ 2 : ℝ) : ℂ) * X.1 i) X.2)
      = S.kirchhoff0 u τ X + ((ε ^ 2 : ℝ) : ℂ) • S.kirchhoff1 τ X := by
  funext v
  rw [G.kirchhoff_eq_sum_current, S.sum_edge]
  simp only [S.current_ein u τ hε, S.current_eout u τ ε, kirchhoff0, kirchhoff1,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The `ε`-independent part of Kirchhoff's operator is injective when the induced graph and
the quotient graph are connected. -/
theorem kirchhoff0_injective (hin : S.inner.Connected) (hout : S.outer.Connected)
    {u : Fin a → ℝ} (hu : ∀ i, 0 < u i) {τ : Fin b → ℝ} (hτ : ∀ j, 0 < τ j) :
    Function.Injective (S.kirchhoff0 u τ) := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  have hout0 : X.2 = 0 := by
    refine S.outer.kirchhoff_injective hout hτ ?_
    rw [map_zero]
    funext j'
    have h := congrFun hX (S.vout j')
    simp only [kirchhoff0, LinearMap.coe_mk, AddHom.coe_mk, incidence_ein_vout,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, incidence_eout_vout,
      Pi.zero_apply] at h
    rw [S.outer.kirchhoff_eq_sum_current]
    exact h
  have hin0 : X.1 = 0 := by
    refine S.inner.kirchhoff_injective hin hu ?_
    rw [map_zero]
    funext i'
    have h := congrFun hX (S.vin i')
    simp only [kirchhoff0, LinearMap.coe_mk, AddHom.coe_mk, incidence_ein_vin, hout0,
      Graph.current_zero, mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply] at h
    rw [S.inner.kirchhoff_eq_sum_current]
    exact h
  exact Prod.ext hin0 hout0

/-- A statement about the vertices other than the last holds if it holds for the inner and for
the outer ones. -/
theorem forall_vert {P : Fin n → Prop} (h1 : ∀ i, P (S.vin i)) (h2 : ∀ j, P (S.vout j))
    (v : Fin n) : P v := by
  rcases hv : S.vert v with i | j
  · have h : S.vin i = v := by rw [vin, ← hv, Equiv.symm_apply_apply]
    exact h ▸ h1 i
  · have h : S.vout j = v := by rw [vout, ← hv, Equiv.symm_apply_apply]
    exact h ▸ h2 j

/-- **The currents when the resistances of the induced subgraph tend to zero.** Let the times
of the inner edges be `ε² u` and those of the outer edges `τ`, and let `p_ε` solve Kirchhoff's
equations of the graph with sources `ℓ`. Let `φ0` solve those of the quotient graph with the
sources `ℓ` at the outer vertices, and `ψ0` those of the induced graph with the sources `ℓ` at
the inner vertices minus the currents of `φ0` which leave them through the outer edges. Then,
as `ε → 0`, the currents through the outer edges tend to those of `φ0` and the currents through
the inner edges tend to those of `ψ0`. -/
theorem tendsto_current (hin : S.inner.Connected) (hout : S.outer.Connected)
    {u : Fin a → ℝ} (hu : ∀ i, 0 < u i) {τ : Fin b → ℝ} (hτ : ∀ j, 0 < τ j)
    (ℓ : Fin n → ℂ) (pε : ℝ → Fin n → ℂ)
    (hp : ∀ ε : ℝ, 0 < ε → G.kirchhoff (S.mergeT (fun i => ε ^ 2 * u i) τ) (pε ε) = ℓ)
    (φ0 : Fin r → ℂ) (hφ : S.outer.kirchhoff τ φ0 = fun j => ℓ (S.vout j))
    (ψ0 : Fin s → ℂ)
    (hψ : S.inner.kirchhoff u ψ0 = fun i => ℓ (S.vin i)
      - ∑ j, (G.incidence (S.eout j) (S.vin i) : ℂ) * S.outer.current τ φ0 j) :
    (∀ j, Tendsto
        (fun ε => G.current (S.mergeT (fun i => ε ^ 2 * u i) τ) (pε ε) (S.eout j))
        (𝓝[>] 0) (𝓝 (S.outer.current τ φ0 j)))
      ∧ ∀ i, Tendsto
        (fun ε => G.current (S.mergeT (fun i => ε ^ 2 * u i) τ) (pε ε) (S.ein i))
        (𝓝[>] 0) (𝓝 (S.inner.current u ψ0 i)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ → (Fin s → ℂ) × (Fin r → ℂ), X = fun ε =>
      (fun i => pε ε (S.vin i) / ((ε ^ 2 : ℝ) : ℂ), fun j => pε ε (S.vout j)) := ⟨_, rfl⟩
  have hmerge : ∀ ε : ℝ, 0 < ε →
      S.merge (fun i => ((ε ^ 2 : ℝ) : ℂ) * (X ε).1 i) (X ε).2 = pε ε := by
    intro ε hε
    have hε2 : ((ε ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hε.ne'
    rw [hX]
    simp only
    have h : (fun i => ((ε ^ 2 : ℝ) : ℂ) * (pε ε (S.vin i) / ((ε ^ 2 : ℝ) : ℂ)))
        = fun i => pε ε (S.vin i) := funext fun i => mul_div_cancel₀ _ hε2
    rw [h]
    exact S.merge_eq (pε ε)
  have hX0 : S.kirchhoff0 u τ (ψ0, φ0) = ℓ := by
    funext v
    refine S.forall_vert (P := fun v => S.kirchhoff0 u τ (ψ0, φ0) v = ℓ v)
      (fun i' => ?_) (fun j' => ?_) v
    · have h := congrFun hψ i'
      rw [S.inner.kirchhoff_eq_sum_current] at h
      simp only [kirchhoff0, LinearMap.coe_mk, AddHom.coe_mk, incidence_ein_vin]
      rw [h]
      ring
    · have h := congrFun hφ j'
      rw [S.outer.kirchhoff_eq_sum_current] at h
      simp only [kirchhoff0, LinearMap.coe_mk, AddHom.coe_mk, incidence_ein_vout,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, incidence_eout_vout]
      exact h
  have hsys : ∀ ε : ℝ, 0 < ε → S.kirchhoff0 u τ (X ε)
      + ((ε ^ 2 : ℝ) : ℂ) • S.kirchhoff1 τ (X ε) = S.kirchhoff0 u τ (ψ0, φ0) := by
    intro ε hε
    rw [← S.kirchhoff_merge u τ hε.ne', hmerge ε hε, hp ε hε, hX0]
  have hlim := tendsto_of_perturbed_linear (S.kirchhoff0 u τ) (S.kirchhoff1 τ)
    (S.kirchhoff0_injective hin hout hu hτ) (ψ0, φ0) X hsys
  have hε2 : Tendsto (fun ε : ℝ => ((ε ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ => ((ε ^ 2 : ℝ) : ℂ) := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero]
      at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine ⟨fun j => ?_, fun i => ?_⟩
  · have hcont1 : Continuous fun Y : (Fin s → ℂ) × (Fin r → ℂ) => S.outer.current τ Y.2 j := by
      unfold Graph.current
      fun_prop
    have hcont2 : Continuous fun Y : (Fin s → ℂ) × (Fin r → ℂ) =>
        (∑ i', (G.incidence (S.eout j) (S.vin i') : ℂ) * Y.1 i') / (τ j : ℂ) := by
      fun_prop
    have h1 := (hcont1.tendsto (ψ0, φ0)).comp hlim
    have h2 := hε2.mul ((hcont2.tendsto (ψ0, φ0)).comp hlim)
    have h3 := h1.add h2
    simp only [zero_mul, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    simp only [Function.comp_apply]
    rw [← S.current_eout u τ ε, hmerge ε hε']
  · have hcont : Continuous fun Y : (Fin s → ℂ) × (Fin r → ℂ) => S.inner.current u Y.1 i := by
      unfold Graph.current
      fun_prop
    have h1 := (hcont.tendsto (ψ0, φ0)).comp hlim
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    simp only [Function.comp_apply]
    rw [← S.current_ein u τ hε'.ne', hmerge ε hε']

end Graph.Split

end HTProof

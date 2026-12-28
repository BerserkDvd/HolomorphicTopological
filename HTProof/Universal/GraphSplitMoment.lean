module

public import HTProof.Universal.GraphSplit
public import HTProof.Universal.GraphTerms
public import HTProof.Analysis.LinearChange

/-!
# Gaussian moments when an induced subgraph shrinks

Layer U of `SPEC.md`, section 3.3; a step towards statement U7. No field appears here.

The Gaussian moment of a graph is the integral over the positions of a product of the functions
`s` along edges against the weight without momenta and shifts. For a splitting of a graph, let
the Schwinger times of the inner edges be `ε² u` and those of the outer edges `τ`. After the
positions of the inner vertices are rescaled by `ε`, the moment of the graph tends to the
product of the moments of the induced graph at `u` and of the quotient graph at `τ`.

* `Graph.sMoment`: the Gaussian moment.
* `Graph.Split.quad_merge`: the quadratic form of the graph at the rescaled positions.
* `Graph.Split.exists_quad_ge`: a lower bound for it which is uniform in `ε ≤ 1`.
* `Graph.Split.tendsto_sMoment`: the limit.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Filter Topology

variable {n M s r a b H T : ℕ}

/-- The Euclidean square of a point is at most twice that of its sum with another point plus
twice that of the other point. -/
theorem Space.esq_le_two_mul_add (p q : Space H T) :
    Space.esq p ≤ 2 * Space.esq (p + q) + 2 * Space.esq q := by
  have h1 : ∀ i : Fin H, ‖p.1 i‖ ^ 2 ≤ 2 * ‖(p + q).1 i‖ ^ 2 + 2 * ‖q.1 i‖ ^ 2 := by
    intro i
    have h := norm_sub_le ((p + q).1 i) (q.1 i)
    have e : (p + q).1 i - q.1 i = p.1 i := by simp
    rw [e] at h
    have hp := pow_le_pow_left₀ (norm_nonneg (p.1 i)) h 2
    nlinarith [sq_nonneg (‖(p + q).1 i‖ - ‖q.1 i‖)]
  have h2 : ∀ j : Fin T, p.2 j ^ 2 ≤ 2 * (p + q).2 j ^ 2 + 2 * q.2 j ^ 2 := by
    intro j
    have e : (p + q).2 j = p.2 j + q.2 j := rfl
    rw [e]
    nlinarith [sq_nonneg (p.2 j + 2 * q.2 j)]
  unfold Space.esq
  calc ∑ i, ‖p.1 i‖ ^ 2 + ∑ j, p.2 j ^ 2
      ≤ ∑ i, (2 * ‖(p + q).1 i‖ ^ 2 + 2 * ‖q.1 i‖ ^ 2)
        + ∑ j, (2 * (p + q).2 j ^ 2 + 2 * q.2 j ^ 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => h1 i) (Finset.sum_le_sum fun j _ => h2 j)
    _ = 2 * (∑ i, ‖(p + q).1 i‖ ^ 2 + ∑ j, (p + q).2 j ^ 2)
        + 2 * (∑ i, ‖q.1 i‖ ^ 2 + ∑ j, q.2 j ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-- The Euclidean square of a point is at most `H + T` times the square of its norm. -/
theorem Space.esq_le_mul_norm_sq (p : Space H T) :
    Space.esq p ≤ ((H + T : ℕ) : ℝ) * ‖p‖ ^ 2 := by
  have h1 : ∀ i : Fin H, ‖p.1 i‖ ^ 2 ≤ ‖p‖ ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm p.1 i).trans (norm_fst_le p)) 2
  have h2 : ∀ j : Fin T, p.2 j ^ 2 ≤ ‖p‖ ^ 2 := fun j => by
    have h : ‖p.2 j‖ ≤ ‖p‖ := (norm_le_pi_norm p.2 j).trans (norm_snd_le p)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [Real.norm_eq_abs, sq_abs] at h'
  unfold Space.esq
  calc ∑ i, ‖p.1 i‖ ^ 2 + ∑ j, p.2 j ^ 2
      ≤ ∑ _i : Fin H, ‖p‖ ^ 2 + ∑ _j : Fin T, ‖p‖ ^ 2 :=
        add_le_add (Finset.sum_le_sum fun i _ => h1 i) (Finset.sum_le_sum fun j _ => h2 j)
    _ = ((H + T : ℕ) : ℝ) * ‖p‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The quadratic form at Schwinger times multiplied by a constant. -/
theorem Graph.quad_const_mul (G : Graph (n + 1) M) (x : Fin n → Space H T) (t : Fin M → ℝ)
    (c : ℝ) : G.quad x (fun e => c * t e) = G.quad x t / c := by
  simp only [Graph.quad, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [div_div, mul_comm (t e) c]

/-- For a connected graph, the Euclidean square of a linear function of the positions is at
most a constant times the quadratic form. -/
theorem Graph.exists_esq_le_quad (G : Graph (n + 1) M) (hG : G.Connected)
    (Λ : (Fin n → Space H T) →L[ℝ] Space H T) {t : Fin M → ℝ} (ht : ∀ e, 0 < t e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → Space H T, Space.esq (Λ x) ≤ C * G.quad x t := by
  obtain ⟨K, -, hb⟩ := G.exists_quadratic_bound (H := H) (T := T) hG
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, Mx = 1 + ∑ e, t e := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ e, t e := Finset.sum_nonneg fun e _ => (ht e).le
  have hM0 : 0 < Mx := by
    rw [hMx]
    linarith
  have hle : ∀ e, 0 < t e ∧ t e ≤ Mx := fun e => ⟨ht e, by
    rw [hMx]
    have h := Finset.single_le_sum (f := t) (fun e _ => (ht e).le) (Finset.mem_univ e)
    linarith⟩
  have hKM : 0 ≤ K ^ 2 * Mx := mul_nonneg (sq_nonneg _) hM0.le
  refine ⟨((H + T : ℕ) : ℝ) * (‖Λ‖ ^ 2 * (K ^ 2 * Mx)),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hKM), fun x => ?_⟩
  have h1 := hb Mx t hM0 hle x
  have h2 : ∑ e, ‖G.anchoredDiff x e‖ ^ 2 / t e ≤ G.quad x t :=
    Finset.sum_le_sum fun e _ =>
      div_le_div_of_nonneg_right (Space.norm_sq_le_esq _) (ht e).le
  have h3 : ‖x‖ ^ 2 ≤ K ^ 2 * Mx * G.quad x t :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hKM)
  have h4 : ‖Λ x‖ ^ 2 ≤ ‖Λ‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (Λ.le_opNorm x) 2
    rwa [mul_pow] at h
  calc Space.esq (Λ x) ≤ ((H + T : ℕ) : ℝ) * ‖Λ x‖ ^ 2 := Space.esq_le_mul_norm_sq _
    _ ≤ ((H + T : ℕ) : ℝ) * (‖Λ‖ ^ 2 * (K ^ 2 * Mx * G.quad x t)) :=
        mul_le_mul_of_nonneg_left
          (h4.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = ((H + T : ℕ) : ℝ) * (‖Λ‖ ^ 2 * (K ^ 2 * Mx)) * G.quad x t := by ring

/-- The integrand of the Gaussian moments, in explicit form. -/
noncomputable def Graph.gaussFun (G : Graph (n + 1) M) (R : Finset (Fin M × Fin T))
    (t : Fin M → ℝ) (x : Fin n → Space H T) : ℂ :=
  (∏ j ∈ R, (((G.anchoredDiff x j.1).2 j.2 / Real.sqrt (t j.1) : ℝ) : ℂ))
    * (((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ M * Complex.exp ((-G.quad x t : ℝ) : ℂ))

/-- **The Gaussian moment** of the functions `s` along a set of edges and directions: the
integral over the positions against the weight without momenta and shifts. -/
noncomputable def Graph.sMoment (G : Graph (n + 1) M) (H : ℕ) {T : ℕ}
    (R : Finset (Fin M × Fin T)) (t : Fin M → ℝ) : ℂ :=
  ∫ x : Fin n → Space H T,
    (∏ j ∈ R, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n M H T)))
      * G.anchoredWeight 0 0 (x, t)

theorem Graph.gaussFun_eq (G : Graph (n + 1) M) (R : Finset (Fin M × Fin T)) {t : Fin M → ℝ}
    (ht : ∀ e, 0 < t e) (x : Fin n → Space H T) :
    (∏ j ∈ R, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n M H T)))
        * G.anchoredWeight 0 0 (x, t)
      = G.gaussFun R t x := by
  rw [Graph.gaussFun, G.anchoredWeight_eq, G.anchoredExponent_zero x ht]
  rfl

theorem Graph.sMoment_eq (G : Graph (n + 1) M) (R : Finset (Fin M × Fin T)) {t : Fin M → ℝ}
    (ht : ∀ e, 0 < t e) :
    G.sMoment H R t = ∫ x : Fin n → Space H T, G.gaussFun R t x := by
  rw [Graph.sMoment]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => G.gaussFun_eq R ht x)

/-- The modulus of the integrand of a Gaussian moment. -/
theorem Graph.norm_gaussFun_le (G : Graph (n + 1) M) (R : Finset (Fin M × Fin T))
    {t : Fin M → ℝ} (ht : ∀ e, 0 < t e) (x : Fin n → Space H T) :
    ‖G.gaussFun R t x‖ ≤ (Real.pi ^ (-(T : ℝ) / 2)) ^ M
      * ((R.card.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp (-(G.quad x t) / 2) := by
  have hπ : 0 ≤ (Real.pi ^ (-(T : ℝ) / 2)) ^ M :=
    pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) M
  have hq : 0 ≤ G.quad x t := G.quad_nonneg x ht
  have hs : ‖∏ j ∈ R, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n M H T))‖
      ≤ Real.sqrt (G.quad x t) ^ R.card := by
    rw [norm_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      fun j _ => G.norm_sCoord_le_sqrt_quad j.1 j.2 x ht
  rw [← G.gaussFun_eq R ht x, norm_mul, G.norm_anchoredWeight_zero x ht]
  calc ‖∏ j ∈ R, sCoord j.2 (G.anchoredEdgeMap j.1 ((x, t) : GraphSpace n M H T))‖
        * ((Real.pi ^ (-(T : ℝ) / 2)) ^ M * Real.exp (-G.quad x t))
      ≤ Real.sqrt (G.quad x t) ^ R.card
        * ((Real.pi ^ (-(T : ℝ) / 2)) ^ M * Real.exp (-G.quad x t)) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg hπ (Real.exp_pos _).le)
    _ = (Real.pi ^ (-(T : ℝ) / 2)) ^ M
        * (Real.sqrt (G.quad x t) ^ R.card * Real.exp (-G.quad x t)) := by ring
    _ ≤ (Real.pi ^ (-(T : ℝ) / 2)) ^ M
        * ((R.card.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-(G.quad x t) / 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_pow_mul_exp_neg_le hq _) hπ
    _ = (Real.pi ^ (-(T : ℝ) / 2)) ^ M
        * ((R.card.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp (-(G.quad x t) / 2) := by
        ring

theorem Graph.continuous_gaussFun (G : Graph (n + 1) M) (R : Finset (Fin M × Fin T))
    (t : Fin M → ℝ) : Continuous (G.gaussFun (H := H) R t) := by
  unfold Graph.gaussFun
  refine (continuous_finsetProd _ fun j _ => ?_).mul (continuous_const.mul ?_)
  · exact Complex.continuous_ofReal.comp (((continuous_apply j.2).comp (continuous_snd.comp
      ((continuous_apply j.1).comp (G.anchoredDiff (H := H) (T := T)).continuous))).div_const _)
  · exact Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp (G.continuous_quad t).neg)

namespace Graph.Split

variable {G : Graph (n + 1) M} (S : G.Split s r a b)

include S in
theorem card_edge : a + b = M := by
  have h := Fintype.card_congr S.edge
  simpa using h.symm

include S in
theorem card_vert : s + r = n := by
  have h := Fintype.card_congr S.vert
  simpa using h.symm

/-- A product over the edges, split into inner and outer edges. -/
theorem prod_edge {A : Type*} [CommMonoid A] (f : Fin M → A) :
    ∏ e, f e = (∏ i, f (S.ein i)) * ∏ j, f (S.eout j) := by
  rw [← S.edge.symm.prod_comp, Fintype.prod_sum_type]
  rfl

/-- The part of a set of pairs (edge, label) on the inner edges. -/
def inR {C : Type*} [Fintype C] [DecidableEq C] (R : Finset (Fin M × C)) : Finset (Fin a × C) :=
  Finset.univ.filter fun k => (S.ein k.1, k.2) ∈ R

/-- The part of a set of pairs (edge, label) on the outer edges. -/
def outR {C : Type*} [Fintype C] [DecidableEq C] (R : Finset (Fin M × C)) :
    Finset (Fin b × C) :=
  Finset.univ.filter fun k => (S.eout k.1, k.2) ∈ R

/-- A product over a set of pairs (edge, label), split into inner and outer edges. -/
theorem prod_split {C : Type*} [Fintype C] [DecidableEq C] {A : Type*} [CommMonoid A]
    (R : Finset (Fin M × C)) (f : Fin M × C → A) :
    ∏ k ∈ R, f k = (∏ k ∈ S.inR R, f (S.ein k.1, k.2)) * ∏ k ∈ S.outR R, f (S.eout k.1, k.2) := by
  have h : ∏ k ∈ R, f k = ∏ e : Fin M, ∏ c : C, if (e, c) ∈ R then f (e, c) else 1 := by
    rw [← Fintype.prod_prod_type' (f := fun e c => if (e, c) ∈ R then f (e, c) else 1),
      ← Finset.prod_filter]
    congr 1
    ext k
    simp
  rw [h, S.prod_edge, inR, outR, Finset.prod_filter, Finset.prod_filter,
    Fintype.prod_prod_type, Fintype.prod_prod_type]

/-- The difference of the positions of the endpoints of an outer edge as inner vertices. -/
noncomputable def shift (j : Fin b) : (Fin s → Space H T) →L[ℝ] Space H T :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s + 1) => Space H T)
      (inIdx S.vert (G.src (S.eout j)))
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s + 1) => Space H T)
      (inIdx S.vert (G.tgt (S.eout j)))).comp (anchorPos s H T)

theorem anchoredDiff_outer_shift (ξ : Fin s → Space H T) (y : Fin r → Space H T) (j : Fin b) :
    G.anchoredDiff (S.merge ξ y) (S.eout j) = S.outer.anchoredDiff y j + S.shift j ξ :=
  S.anchoredDiff_outer ξ y j

/-- The quadratic form of the graph when the inner positions are rescaled by `ε` and the inner
Schwinger times by `ε²`. -/
theorem quad_merge {ε : ℝ} (hε : ε ≠ 0) (u : Fin a → ℝ) (τ : Fin b → ℝ)
    (ξ : Fin s → Space H T) (y : Fin r → Space H T) :
    G.quad (S.merge (ε • ξ) y) (S.mergeT (fun i => ε ^ 2 * u i) τ)
      = S.inner.quad ξ u
        + ∑ j, Space.esq (S.outer.anchoredDiff y j + ε • S.shift j ξ) / τ j := by
  unfold Graph.quad
  rw [S.sum_edge]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.anchoredDiff_inner, map_smul, Pi.smul_apply, Space.esq_smul, S.mergeT_ein,
      mul_div_mul_left _ _ (pow_ne_zero 2 hε)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [S.anchoredDiff_outer_shift, map_smul, S.mergeT_eout]

/-- **A lower bound for the quadratic form, uniform in `ε ≤ 1`.** -/
theorem exists_quad_ge (hin : S.inner.Connected) {u : Fin a → ℝ} (hu : ∀ i, 0 < u i)
    {τ : Fin b → ℝ} (hτ : ∀ j, 0 < τ j) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (ξ : Fin s → Space H T) (y : Fin r → Space H T),
        S.inner.quad ξ u / 2 + κ * S.outer.quad y τ
          ≤ G.quad (S.merge (ε • ξ) y) (S.mergeT (fun i => ε ^ 2 * u i) τ) := by
  have hC : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Fin s → Space H T,
      Space.esq (S.shift j ξ) ≤ C * S.inner.quad ξ u :=
    fun j => S.inner.exists_esq_le_quad hin (S.shift j) hu
  choose C hC0 hCb using hC
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = ∑ j, C j / τ j := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    exact Finset.sum_nonneg fun j _ => div_nonneg (hC0 j) (hτ j).le
  have hD : (0 : ℝ) < 2 * (1 + 2 * C₁) := by linarith
  refine ⟨1 / (2 * (1 + 2 * C₁)), one_div_pos.mpr hD, fun ε hε hε1 ξ y => ?_⟩
  rw [S.quad_merge hε.ne']
  obtain ⟨O, hO⟩ : ∃ O : ℝ,
      O = ∑ j, Space.esq (S.outer.anchoredDiff y j + ε • S.shift j ξ) / τ j := ⟨_, rfl⟩
  have hqin : 0 ≤ S.inner.quad ξ u := S.inner.quad_nonneg ξ hu
  have hO0 : 0 ≤ O := by
    rw [hO]
    exact Finset.sum_nonneg fun j _ => div_nonneg (Space.esq_nonneg _) (hτ j).le
  have hOge : S.outer.quad y τ / 2 - C₁ * S.inner.quad ξ u ≤ O := by
    rw [hO, hC₁, Graph.quad, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := Space.esq_le_two_mul_add (S.outer.anchoredDiff y j) (ε • S.shift j ξ)
    have h2 : Space.esq (ε • S.shift j ξ) ≤ C j * S.inner.quad ξ u := by
      rw [Space.esq_smul]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      calc ε ^ 2 * Space.esq (S.shift j ξ) ≤ 1 * Space.esq (S.shift j ξ) :=
            mul_le_mul_of_nonneg_right hε2 (Space.esq_nonneg _)
        _ = Space.esq (S.shift j ξ) := one_mul _
        _ ≤ C j * S.inner.quad ξ u := hCb j ξ
    have h3 : Space.esq (S.outer.anchoredDiff y j) / 2 - C j * S.inner.quad ξ u
        ≤ Space.esq (S.outer.anchoredDiff y j + ε • S.shift j ξ) := by linarith
    calc Space.esq (S.outer.anchoredDiff y j) / τ j / 2 - C j / τ j * S.inner.quad ξ u
        = (Space.esq (S.outer.anchoredDiff y j) / 2 - C j * S.inner.quad ξ u) / τ j := by
          ring
      _ ≤ Space.esq (S.outer.anchoredDiff y j + ε • S.shift j ξ) / τ j :=
          div_le_div_of_nonneg_right h3 (hτ j).le
  rw [← hO]
  have h5 : S.outer.quad y τ ≤ 2 * (1 + 2 * C₁) * (S.inner.quad ξ u / 2 + O) := by
    nlinarith [mul_nonneg hC₁0 hO0, mul_nonneg hC₁0 hqin]
  have h6 : 1 / (2 * (1 + 2 * C₁)) * S.outer.quad y τ ≤ S.inner.quad ξ u / 2 + O := by
    rw [one_div, inv_mul_le_iff₀ hD]
    exact h5
  linarith

/-- The inner and outer positions as the positions of the graph: a measurable equivalence. -/
noncomputable def mergeEquiv :
    ((Fin s → Space H T) × (Fin r → Space H T)) ≃ᵐ (Fin n → Space H T) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin r => Space H T)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space H T) S.vert.symm)

theorem mergeEquiv_apply (p : (Fin s → Space H T) × (Fin r → Space H T)) :
    S.mergeEquiv p = S.merge p.1 p.2 := by
  funext v
  have h := MeasurableEquiv.piCongrLeft_apply_apply S.vert.symm (β := fun _ => Space H T)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin r => Space H T)).symm p) (S.vert v)
  rw [Equiv.symm_apply_apply] at h
  rw [mergeEquiv, MeasurableEquiv.trans_apply, h, merge]
  rcases S.vert v with i | j <;> rfl

theorem measurePreserving_mergeEquiv :
    MeasurePreserving (S.mergeEquiv (H := H) (T := T)) volume volume :=
  (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin s ⊕ Fin r => (volume : Measure (Space H T)))).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => Space H T) S.vert.symm)

/-- The integral over the positions of the graph as an integral over the inner positions,
rescaled by `ε`, and the outer positions. No integrability is needed. -/
theorem integral_merge {ε : ℝ} (hε : 0 < ε) (g : (Fin n → Space H T) → ℂ) :
    ∫ x, g x = ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)
      * ∫ p : (Fin s → Space H T) × (Fin r → Space H T), g (S.merge (ε • p.1) p.2) := by
  have h1 : ∫ p : (Fin s → Space H T) × (Fin r → Space H T), g (S.merge p.1 p.2)
      = ∫ x, g x := by
    have h := (S.measurePreserving_mergeEquiv (H := H) (T := T)).integral_comp' g
    simp only [S.mergeEquiv_apply] at h
    exact h
  have hfin : Module.finrank ℝ (Fin s → Space H T) = (2 * H + T) * s := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_space, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  have h2 := integral_prod_smul_fst (volume : Measure (Fin s → Space H T))
    (volume : Measure (Fin r → Space H T)) hε.ne'
    (fun p : (Fin s → Space H T) × (Fin r → Space H T) => g (S.merge p.1 p.2))
  rw [hfin] at h2
  have hpos : 0 < ε ^ ((2 * H + T) * s) := pow_pos hε _
  rw [← h1]
  change _ = ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)
    * ∫ p : (Fin s → Space H T) × (Fin r → Space H T), g (S.merge (ε • p.1) p.2)
      ∂((volume : Measure (Fin s → Space H T)).prod (volume : Measure (Fin r → Space H T)))
  rw [h2, abs_of_pos (inv_pos.mpr hpos), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
  rfl

/-- The integrand of the moment of the graph at the rescaled positions, as a function of `ε`
and of the inner and outer positions. For `ε = 0` it is the product of the integrands of the
induced graph and of the quotient graph. -/
noncomputable def momentFamily (R : Finset (Fin M × Fin T)) (u : Fin a → ℝ) (τ : Fin b → ℝ)
    (ε : ℝ) (p : (Fin s → Space H T) × (Fin r → Space H T)) : ℂ :=
  S.inner.gaussFun (S.inR R) u p.1
    * ((∏ k ∈ S.outR R, (((S.outer.anchoredDiff p.2 k.1 + ε • S.shift k.1 p.1).2 k.2
          / Real.sqrt (τ k.1) : ℝ) : ℂ))
      * (((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ b
        * Complex.exp ((-(∑ j, Space.esq (S.outer.anchoredDiff p.2 j + ε • S.shift j p.1)
            / τ j) : ℝ) : ℂ)))

theorem gaussFun_merge {ε : ℝ} (hε : 0 < ε) (R : Finset (Fin M × Fin T)) (u : Fin a → ℝ)
    (τ : Fin b → ℝ) (p : (Fin s → Space H T) × (Fin r → Space H T)) :
    G.gaussFun R (S.mergeT (fun i => ε ^ 2 * u i) τ) (S.merge (ε • p.1) p.2)
      = S.momentFamily R u τ ε p := by
  obtain ⟨ξ, y⟩ := p
  have hI : ∀ k : Fin a × Fin T,
      (((G.anchoredDiff (S.merge (ε • ξ) y) (S.ein k.1)).2 k.2
          / Real.sqrt (S.mergeT (fun i => ε ^ 2 * u i) τ (S.ein k.1)) : ℝ) : ℂ)
        = (((S.inner.anchoredDiff ξ k.1).2 k.2 / Real.sqrt (u k.1) : ℝ) : ℂ) := by
    intro k
    congr 1
    rw [S.anchoredDiff_inner, map_smul, S.mergeT_ein, Real.sqrt_mul (sq_nonneg ε),
      Real.sqrt_sq hε.le]
    change ε * (S.inner.anchoredDiff ξ k.1).2 k.2 / (ε * Real.sqrt (u k.1)) = _
    rw [mul_div_mul_left _ _ hε.ne']
  have hO : ∀ k : Fin b × Fin T,
      (((G.anchoredDiff (S.merge (ε • ξ) y) (S.eout k.1)).2 k.2
          / Real.sqrt (S.mergeT (fun i => ε ^ 2 * u i) τ (S.eout k.1)) : ℝ) : ℂ)
        = (((S.outer.anchoredDiff y k.1 + ε • S.shift k.1 ξ).2 k.2
          / Real.sqrt (τ k.1) : ℝ) : ℂ) := by
    intro k
    rw [S.anchoredDiff_outer_shift, map_smul, S.mergeT_eout]
  have hM : ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ M
      = ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ a * ((Real.pi ^ (-(T : ℝ) / 2) : ℝ) : ℂ) ^ b := by
    rw [← pow_add, S.card_edge]
  rw [Graph.gaussFun, S.prod_split R, S.quad_merge hε.ne', momentFamily, Graph.gaussFun, hM]
  simp only [hI, hO]
  rw [neg_add, Complex.ofReal_add, Complex.exp_add]
  ring

theorem momentFamily_zero (R : Finset (Fin M × Fin T)) (u : Fin a → ℝ) (τ : Fin b → ℝ)
    (p : (Fin s → Space H T) × (Fin r → Space H T)) :
    S.momentFamily R u τ 0 p
      = S.inner.gaussFun (S.inR R) u p.1 * S.outer.gaussFun (S.outR R) τ p.2 := by
  simp only [momentFamily, zero_smul, add_zero, Graph.gaussFun, Graph.quad]

theorem continuous_momentFamily (R : Finset (Fin M × Fin T)) (u : Fin a → ℝ) (τ : Fin b → ℝ) :
    Continuous fun q : ℝ × ((Fin s → Space H T) × (Fin r → Space H T)) =>
      S.momentFamily R u τ q.1 q.2 := by
  have hD : ∀ j : Fin b, Continuous fun q : ℝ × ((Fin s → Space H T) × (Fin r → Space H T)) =>
      S.outer.anchoredDiff q.2.2 j + q.1 • S.shift j q.2.1 := fun j =>
    ((continuous_apply j).comp ((S.outer.anchoredDiff (H := H) (T := T)).continuous.comp
        (continuous_snd.comp continuous_snd))).add
      (continuous_fst.smul ((S.shift j).continuous.comp (continuous_fst.comp continuous_snd)))
  unfold momentFamily
  refine ((S.inner.continuous_gaussFun (S.inR R) u).comp
    (continuous_fst.comp continuous_snd)).mul
    ((continuous_finsetProd _ fun k _ => ?_).mul (continuous_const.mul ?_))
  · exact Complex.continuous_ofReal.comp
      (((continuous_apply k.2).comp (continuous_snd.comp (hD k.1))).div_const _)
  · exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ =>
        (Space.continuous_esq.comp (hD j)).div_const _).neg)

/-- The split Gaussian moment against any bounded continuous function
of the relative positions. At the limit the function restricts to the
quotient and the inner moment factors out. -/
theorem tendsto_weightedMoment (hin : S.inner.Connected) (hout : S.outer.Connected)
    {u : Fin a → ℝ} (hu : ∀ i, 0 < u i) {τ : Fin b → ℝ} (hτ : ∀ j, 0 < τ j)
    (R : Finset (Fin M × Fin T)) {g : (Fin n → Space H T) → ℂ} (hg : Continuous g)
    {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun ε : ℝ => ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹ *
        ∫ x, g x * G.gaussFun R (S.mergeT (fun i => ε ^ 2 * u i) τ) x) (𝓝[>] 0)
      (𝓝 (S.inner.sMoment H (S.inR R) u *
        ∫ y, g (S.merge 0 y) * S.outer.gaussFun (S.outR R) τ y)) := by
  let J := fun (ε : ℝ) (p : (Fin s → Space H T) × (Fin r → Space H T)) =>
    g (S.merge (ε • p.1) p.2) * S.momentFamily R u τ ε p
  have hJ : Continuous fun q : ℝ × ((Fin s → Space H T) × (Fin r → Space H T)) =>
      J q.1 q.2 := by
    refine (hg.comp (continuous_pi fun i => ?_)).mul (S.continuous_momentFamily R u τ)
    simp only [merge]
    cases S.vert i with
    | inl j => exact continuous_fst.smul ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    | inr j => exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hpos_t : ∀ ε : ℝ, 0 < ε → ∀ e, 0 < S.mergeT (fun i => ε ^ 2 * u i) τ e := by
    intro ε hε e
    unfold mergeT
    rcases S.edge e with i | j
    · exact mul_pos (pow_pos hε 2) (hu i)
    · exact hτ j
  have hfam : ∀ ε : ℝ, 0 < ε → ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹
        * (∫ x, g x * G.gaussFun R (S.mergeT (fun i => ε ^ 2 * u i) τ) x)
      = ∫ p : (Fin s → Space H T) × (Fin r → Space H T), J ε p := by
    intro ε hε
    have hne : ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos hε _).ne'
    rw [S.integral_merge hε, ← mul_assoc, inv_mul_cancel₀ hne,
      one_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [J, S.gaussFun_merge hε R u τ p]
  obtain ⟨κ, hκ, hge⟩ := S.exists_quad_ge (H := H) (T := T) hin hu hτ
  obtain ⟨Cin, -, hCin⟩ := S.inner.exists_integral_exp_quad_le (H := H) (T := T) hin
  obtain ⟨Cout, -, hCout⟩ := S.outer.exists_integral_exp_quad_le (H := H) (T := T) hout
  have hI1 := (hCin (fun i => 2 * u i) fun i => mul_pos two_pos (hu i)).1
  have hI2 := (hCout (fun j => 1 / κ * τ j)
    fun j => mul_pos (one_div_pos.mpr hκ) (hτ j)).1
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (Real.pi ^ (-(T : ℝ) / 2)) ^ M
      * ((R.card.factorial : ℝ) * Real.exp (1 / 2)) := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by
    rw [hc0]
    exact mul_nonneg (pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) M)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  obtain ⟨bound, hbound⟩ : ∃ bound : (Fin s → Space H T) × (Fin r → Space H T) → ℝ,
      bound = fun p => c0 * (Real.exp (-(S.inner.quad p.1 fun i => 2 * u i) / 2)
        * Real.exp (-(S.outer.quad p.2 fun j => 1 / κ * τ j) / 2)) := ⟨_, rfl⟩
  have hbint : Integrable bound volume := by
    rw [hbound]
    exact (hI1.mul_prod hI2).const_mul c0
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (0 : ℝ)) (F := J) (f := J 0) (fun p => B * bound p)
    ?_ ?_ (hbint.const_mul B) ?_
  · have h0 : (∫ p, J 0 p) = S.inner.sMoment H (S.inR R) u *
        ∫ y, g (S.merge 0 y) * S.outer.gaussFun (S.outR R) τ y := by
      rw [S.inner.sMoment_eq _ hu, ← integral_prod_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [J, S.momentFamily_zero, zero_smul]
      ring
    rw [← h0]
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hfam ε hε).symm)
  · exact Eventually.of_forall fun ε =>
      (hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine Eventually.of_forall fun p => ?_
    unfold J
    rw [norm_mul]
    refine mul_le_mul (hb _) ?_ (norm_nonneg _) ((norm_nonneg (g 0)).trans (hb 0))
    rw [← S.gaussFun_merge hε.1 R u τ p, hbound]
    refine (G.norm_gaussFun_le R (hpos_t ε hε.1) _).trans ?_
    beta_reduce
    rw [← hc0, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc00
    rw [Graph.quad_const_mul, Graph.quad_const_mul]
    have h := hge ε hε.1 hε.2 p.1 p.2
    have e : S.outer.quad p.2 τ / (1 / κ) = κ * S.outer.quad p.2 τ := by
      field_simp
    rw [e]
    linarith
  · exact Eventually.of_forall fun p => ((hJ.comp (continuous_id.prodMk
      (continuous_const (y := p)))).tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The Gaussian moment when an induced subgraph shrinks.** Let the Schwinger times of the
inner edges be `ε² u` and those of the outer edges `τ`. As `ε → 0`, the moment of the graph
divided by `ε ^ ((2 H + T) s)`, with `s` the number of inner vertices other than the last,
tends to the product of the moments of the induced graph at `u` and of the quotient graph at
`τ`. -/
theorem tendsto_sMoment (hin : S.inner.Connected) (hout : S.outer.Connected)
    {u : Fin a → ℝ} (hu : ∀ i, 0 < u i) {τ : Fin b → ℝ} (hτ : ∀ j, 0 < τ j)
    (R : Finset (Fin M × Fin T)) :
    Tendsto (fun ε : ℝ => ((ε ^ ((2 * H + T) * s) : ℝ) : ℂ)⁻¹
        * G.sMoment H R (S.mergeT (fun i => ε ^ 2 * u i) τ)) (𝓝[>] 0)
      (𝓝 (S.inner.sMoment H (S.inR R) u * S.outer.sMoment H (S.outR R) τ)) := by
  have h := S.tendsto_weightedMoment (H := H) hin hout hu hτ R
    (g := fun _ => (1 : ℂ)) continuous_const (B := 1) (fun _ => (norm_one (α := ℂ)).le)
  have hp (ε : ℝ) (he : 0 < ε) : ∀ e, 0 < S.mergeT (fun i => ε ^ 2 * u i) τ e := by
    intro e
    unfold mergeT
    rcases S.edge e with i | j
    · exact mul_pos (pow_pos he _) (hu i)
    · exact hτ j
  rw [S.outer.sMoment_eq _ hτ]
  simp only [one_mul] at h
  exact h.congr' (eventually_nhdsWithin_of_forall fun ε he => by
    dsimp only
    rw [G.sMoment_eq _ (hp ε he)])

end Graph.Split

end HTProof

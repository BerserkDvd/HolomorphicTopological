module

public import HTProof.Universal.GraphShift

/-!
# Kirchhoff's equations on a graph

Layer U of `SPEC.md`, section 3.3; a step towards statement U6. No field appears here.

Think of the Schwinger time `t_e` as the resistance of the edge `e`. A potential on the
vertices gives the current `(φ(e(0)) - φ(e(1))) / t_e` through each edge.

* `Graph.abs_flow_le`: the maximum principle. The current through an edge is at most the sum
  over the vertices of the absolute values of the net currents out of the vertices.
* `Graph.exists_kirchhoff`: for a connected graph and momenta `λ`, there are positions `x₀`
  whose functions `y^a = x̄^a / t` along the edges have the momenta as net currents out of the
  vertices: `G.shiftFun v a (x₀, t) = λ_v^a`.
* `Graph.norm_yCoord_le_of_kirchhoff`: these currents are bounded by the momenta, uniformly in
  the Schwinger times.
-/

@[expose] public section

namespace HTProof

open Complex

variable {n m H T : ℕ}

/-- The maximum principle for a flow which goes down a potential: if `y_e` has the sign of
`φ(e(0)) - φ(e(1))` and vanishes with it, then `|y_e|` is at most the sum over the vertices of
the absolute values of the net flows out of the vertices. -/
theorem Graph.abs_flow_le {N : ℕ} (G : Graph N m) (φ : Fin N → ℝ) (y : Fin m → ℝ)
    (hy : ∀ e, 0 ≤ y e * (φ (G.src e) - φ (G.tgt e)))
    (hy0 : ∀ e, φ (G.src e) = φ (G.tgt e) → y e = 0) (e : Fin m) :
    |y e| ≤ ∑ v, |∑ e', ((if G.src e' = v then (1 : ℝ) else 0)
        - (if G.tgt e' = v then 1 else 0)) * y e'| := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max (φ (G.src e)) (φ (G.tgt e)) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin N → ℝ, χ = fun v => if c ≤ φ v then 1 else 0 := ⟨_, rfl⟩
  have hsum : ∑ v, χ v * ∑ e', ((if G.src e' = v then (1 : ℝ) else 0)
        - (if G.tgt e' = v then 1 else 0)) * y e'
      = ∑ e', (χ (G.src e') - χ (G.tgt e')) * y e' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    have h1 : ∀ v, χ v * (((if G.src e' = v then (1 : ℝ) else 0)
          - (if G.tgt e' = v then 1 else 0)) * y e')
        = ((if G.src e' = v then χ v else 0) - (if G.tgt e' = v then χ v else 0)) * y e' :=
      fun v => by
        by_cases hs : G.src e' = v <;> by_cases ht : G.tgt e' = v <;> simp [hs, ht]
    simp only [h1]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  have hterm : ∀ e', 0 ≤ (χ (G.src e') - χ (G.tgt e')) * y e' := by
    intro e'
    rw [hχ]
    by_cases h1 : c ≤ φ (G.src e') <;> by_cases h2 : c ≤ φ (G.tgt e')
    · simp [h1, h2]
    · have hpos : 0 < φ (G.src e') - φ (G.tgt e') := by linarith [not_le.mp h2]
      simp only [h1, h2, ↓reduceIte, sub_zero, one_mul]
      exact nonneg_of_mul_nonneg_left (hy e') hpos
    · have hneg : φ (G.src e') - φ (G.tgt e') < 0 := by linarith [not_le.mp h1]
      simp only [h1, h2, ↓reduceIte, zero_sub, neg_one_mul]
      have h := hy e'
      nlinarith
    · simp [h1, h2]
  have he : |y e| ≤ (χ (G.src e) - χ (G.tgt e)) * y e := by
    rw [hχ]
    rcases lt_trichotomy (φ (G.src e)) (φ (G.tgt e)) with h | h | h
    · have hc' : c = φ (G.tgt e) := by rw [hc]; exact max_eq_right h.le
      have h1 : ¬ c ≤ φ (G.src e) := by rw [hc']; exact not_le.mpr h
      have h2 : c ≤ φ (G.tgt e) := hc'.le
      have hneg : φ (G.src e) - φ (G.tgt e) < 0 := by linarith
      have hy0' : y e ≤ 0 := by
        have h' := hy e
        nlinarith
      simp only [h1, h2, ↓reduceIte, zero_sub, neg_one_mul]
      rw [abs_of_nonpos hy0']
    · rw [hy0 e h]
      simp
    · have hc' : c = φ (G.src e) := by rw [hc]; exact max_eq_left h.le
      have h1 : c ≤ φ (G.src e) := hc'.le
      have h2 : ¬ c ≤ φ (G.tgt e) := by rw [hc']; exact not_le.mpr h
      have hpos : 0 < φ (G.src e) - φ (G.tgt e) := by linarith
      have hy0' : 0 ≤ y e := nonneg_of_mul_nonneg_left (hy e) hpos
      simp only [h1, h2, ↓reduceIte, sub_zero, one_mul]
      rw [abs_of_nonneg hy0']
  have hχ01 : ∀ v, |χ v| ≤ 1 := fun v => by
    rw [hχ]
    by_cases h : c ≤ φ v <;> simp [h]
  calc |y e| ≤ (χ (G.src e) - χ (G.tgt e)) * y e := he
    _ ≤ ∑ e', (χ (G.src e') - χ (G.tgt e')) * y e' :=
        Finset.single_le_sum (fun e' _ => hterm e') (Finset.mem_univ e)
    _ = ∑ v, χ v * ∑ e', ((if G.src e' = v then (1 : ℝ) else 0)
          - (if G.tgt e' = v then 1 else 0)) * y e' := hsum.symm
    _ ≤ ∑ v, |∑ e', ((if G.src e' = v then (1 : ℝ) else 0)
          - (if G.tgt e' = v then 1 else 0)) * y e'| := by
        refine Finset.sum_le_sum fun v _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 v)

/-- The differences of the positions along the edges, in terms of the incidences. -/
theorem Graph.anchoredDiff_eq_sum (G : Graph (n + 1) m) (x : Fin n → Space H T) (e : Fin m) :
    G.anchoredDiff x e = ∑ w, G.incidence e w • x w := by
  have h : ∀ u : Fin (n + 1), anchorPos n H T x u
      = ∑ w, (if u = Fin.castSucc w then (1 : ℝ) else 0) • x w := by
    intro u
    refine Fin.lastCases ?_ (fun u' => ?_) u
    · rw [anchorPos_last]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      simp [(Fin.castSucc_lt_last w).ne']
    · rw [anchorPos_castSucc]
      simp [Fin.castSucc_inj]
  rw [G.anchoredDiff_apply, h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Graph.incidence, sub_smul]

/-- The function `y^a` along an edge, in terms of the incidences. -/
theorem Graph.yCoord_anchored (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (x : Fin n → Space H T) (t : Fin m → ℝ) :
    yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))
      = (starRingEnd ℂ) (∑ w, (G.incidence e w : ℂ) * (x w).1 a) / (t e : ℂ) := by
  have h : (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T)).1.1 a
      = ∑ w, (G.incidence e w : ℂ) * (x w).1 a := by
    rw [G.anchoredEdgeMap_fst, G.anchoredDiff_eq_sum]
    simp [Prod.fst_sum, Finset.sum_apply]
  simp only [yCoord]
  rw [h]
  rfl

/-- The Kirchhoff operator on the potentials of the vertices other than the last, with the
last vertex at potential zero: the net currents out of the vertices. -/
noncomputable def Graph.kirchhoff (G : Graph (n + 1) m) (t : Fin m → ℝ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun b v := ∑ e, (G.incidence e v : ℂ) * ((∑ w, (G.incidence e w : ℂ) * b w) / (t e : ℂ))
  map_add' b b' := by
    funext v
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c b := by
    funext v
    have h : ∀ e, ∑ w, (G.incidence e w : ℂ) * (c * b w)
        = c * ∑ w, (G.incidence e w : ℂ) * b w := fun e => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring

theorem Graph.kirchhoff_apply (G : Graph (n + 1) m) (t : Fin m → ℝ) (b : Fin n → ℂ)
    (v : Fin n) :
    G.kirchhoff t b v
      = ∑ e, (G.incidence e v : ℂ) * ((∑ w, (G.incidence e w : ℂ) * b w) / (t e : ℂ)) := rfl

/-- The energy of a potential: the pairing of the potential with its net currents. -/
theorem Graph.sum_conj_mul_kirchhoff (G : Graph (n + 1) m) (t : Fin m → ℝ) (b : Fin n → ℂ) :
    ∑ v, (starRingEnd ℂ) (b v) * G.kirchhoff t b v
      = ((∑ e, Complex.normSq (∑ w, (G.incidence e w : ℂ) * b w) / t e : ℝ) : ℂ) := by
  have hconj : ∀ e, (starRingEnd ℂ) (∑ w, (G.incidence e w : ℂ) * b w)
      = ∑ v, (G.incidence e v : ℂ) * (starRingEnd ℂ) (b v) := fun e => by
    simp [map_sum]
  have hterm : ∀ e, ∑ v, (starRingEnd ℂ) (b v)
        * ((G.incidence e v : ℂ) * ((∑ w, (G.incidence e w : ℂ) * b w) / (t e : ℂ)))
      = ((Complex.normSq (∑ w, (G.incidence e w : ℂ) * b w) : ℝ) : ℂ) / (t e : ℂ) := fun e => by
    rw [Complex.normSq_eq_conj_mul_self, hconj, mul_div_assoc]
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  calc ∑ v, (starRingEnd ℂ) (b v) * G.kirchhoff t b v
      = ∑ v, ∑ e, (starRingEnd ℂ) (b v)
          * ((G.incidence e v : ℂ) * ((∑ w, (G.incidence e w : ℂ) * b w) / (t e : ℂ))) :=
        Finset.sum_congr rfl fun v _ => by rw [G.kirchhoff_apply, Finset.mul_sum]
    _ = ∑ e, ∑ v, (starRingEnd ℂ) (b v)
          * ((G.incidence e v : ℂ) * ((∑ w, (G.incidence e w : ℂ) * b w) / (t e : ℂ))) :=
        Finset.sum_comm
    _ = ∑ e, ((Complex.normSq (∑ w, (G.incidence e w : ℂ) * b w) : ℝ) : ℂ) / (t e : ℂ) :=
        Finset.sum_congr rfl fun e _ => hterm e
    _ = ((∑ e, Complex.normSq (∑ w, (G.incidence e w : ℂ) * b w) / t e : ℝ) : ℂ) := by
        push_cast
        rfl

/-- For a connected graph and positive times the Kirchhoff operator is injective. -/
theorem Graph.kirchhoff_injective (G : Graph (n + 1) m) (hG : G.Connected) {t : Fin m → ℝ}
    (ht : ∀ e, 0 < t e) : Function.Injective (G.kirchhoff t) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hE := G.sum_conj_mul_kirchhoff t b
  rw [hb] at hE
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hE
  have hE' : ∑ e, Complex.normSq (∑ w, (G.incidence e w : ℂ) * b w) / t e = 0 := by
    exact_mod_cast hE.symm
  have hzero : ∀ e, ∑ w, (G.incidence e w : ℂ) * b w = 0 := by
    intro e
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
      div_nonneg (Complex.normSq_nonneg _) (ht e).le).mp hE' e (Finset.mem_univ e)
    have h' : Complex.normSq (∑ w, (G.incidence e w : ℂ) * b w) = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h (ht e).ne'
    exact Complex.normSq_eq_zero.mp h'
  -- positions in `ℂ × ℝ⁰` with the potential as coordinate
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Space 1 0, x = fun v => (fun _ => b v, fun _ => 0) :=
    ⟨_, rfl⟩
  have hdiff : G.anchoredDiff x = 0 := by
    funext e
    rw [G.anchoredDiff_eq_sum]
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    have h := hzero e
    rw [hx]
    simpa [Prod.fst_sum, Finset.sum_apply] using h
  have hx0 : x = 0 := G.anchoredDiff_injective hG (by rw [hdiff, map_zero])
  funext v
  have h := congrArg (fun y : Fin n → Space 1 0 => (y v).1 0) hx0
  rw [hx] at h
  exact h

/-- **Kirchhoff's equations have a solution.** For a connected graph, positive Schwinger times
and momenta `λ`, there are positions `x₀`, with vanishing topological coordinates, such that
the functions `y^a` along the edges have net current `λ_v^a` out of each vertex `v`. -/
theorem Graph.exists_kirchhoff (G : Graph (n + 1) m) (hG : G.Connected)
    (lam : Fin n → Fin H → ℂ) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    ∃ x₀ : Fin n → Space H T, (∀ v, (x₀ v).2 = 0)
      ∧ ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a := by
  have hsurj : Function.Surjective (G.kirchhoff t) :=
    LinearMap.surjective_of_injective (G.kirchhoff_injective hG ht)
  choose b hb using fun a : Fin H => hsurj (fun v => lam v a)
  refine ⟨fun v => (fun a => (starRingEnd ℂ) (b a v), 0), fun v => rfl, fun v a => ?_⟩
  have h := congrFun (hb a) v
  rw [← h, Graph.shiftFun, G.kirchhoff_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G.yCoord_anchored]
  have hc : (starRingEnd ℂ) (∑ w, (G.incidence e w : ℂ) * (starRingEnd ℂ) (b a w))
      = ∑ w, (G.incidence e w : ℂ) * b a w := by
    simp [map_sum]
  rw [hc]

/-- The function `y^a` along an edge as a difference of the antiholomorphic coordinates of the
endpoints. -/
theorem Graph.yCoord_anchored_eq_sub (G : Graph (n + 1) m) (e : Fin m) (a : Fin H)
    (x : Fin n → Space H T) (t : Fin m → ℝ) :
    yCoord a (G.anchoredEdgeMap e ((x, t) : GraphSpace n m H T))
      = ((starRingEnd ℂ) ((anchorPos n H T x (G.src e)).1 a)
          - (starRingEnd ℂ) ((anchorPos n H T x (G.tgt e)).1 a)) / (t e : ℂ) := by
  simp only [yCoord]
  rw [← map_sub]
  rfl

/-- A real-linear functional of norm at most one, applied to a current of a solution of
Kirchhoff's equations, is bounded by the momenta. -/
theorem Graph.abs_apply_yCoord_le (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (x₀ : Fin n → Space H T)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a) (F : ℂ →ₗ[ℝ] ℝ)
    (hF : ∀ w, |F w| ≤ ‖w‖) (e : Fin m) (a : Fin H) :
    |F (yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)))|
      ≤ 2 * ∑ v, ‖lam v a‖ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (n + 1) → ℝ,
      φ = fun w => F ((starRingEnd ℂ) ((anchorPos n H T x₀ w).1 a)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin m → ℝ, y = fun e' =>
      F (yCoord a (G.anchoredEdgeMap e' ((x₀, t) : GraphSpace n m H T))) := ⟨_, rfl⟩
  have hFdiv : ∀ (w : ℂ) (r : ℝ), F (w / (r : ℂ)) = F w / r := fun w r => by
    have h1 : w / (r : ℂ) = r⁻¹ • w := by
      rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    rw [h1, map_smul, smul_eq_mul, div_eq_inv_mul]
  have hyφ : ∀ e', y e' = (φ (G.src e') - φ (G.tgt e')) / t e' := by
    intro e'
    rw [hy, hφ]
    simp only
    rw [G.yCoord_anchored_eq_sub, hFdiv, map_sub]
  have h1 : ∀ e', 0 ≤ y e' * (φ (G.src e') - φ (G.tgt e')) := fun e' => by
    rw [hyφ]
    have h : 0 ≤ (φ (G.src e') - φ (G.tgt e')) ^ 2 / t e' :=
      div_nonneg (sq_nonneg _) (ht e').le
    calc (0 : ℝ) ≤ (φ (G.src e') - φ (G.tgt e')) ^ 2 / t e' := h
      _ = (φ (G.src e') - φ (G.tgt e')) / t e' * (φ (G.src e') - φ (G.tgt e')) := by ring
  have h2 : ∀ e', φ (G.src e') = φ (G.tgt e') → y e' = 0 := fun e' h => by
    rw [hyφ, h, sub_self, zero_div]
  have hmax := G.abs_flow_le φ y h1 h2 e
  have hdiv : ∀ v : Fin n, ∑ e', G.incidence e' v * y e' = F (lam v a) := by
    intro v
    rw [← hk v a, Graph.shiftFun, map_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hy]
    simp only
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  have hlast : ∑ e', ((if G.src e' = Fin.last n then (1 : ℝ) else 0)
        - (if G.tgt e' = Fin.last n then 1 else 0)) * y e' = -∑ v, F (lam v a) := by
    have h : ∀ e', ((if G.src e' = Fin.last n then (1 : ℝ) else 0)
        - (if G.tgt e' = Fin.last n then 1 else 0)) = -∑ v, G.incidence e' v := fun e' => by
      have h' := G.incidenceLast_add_sum e'
      rw [Graph.incidenceLast] at h'
      linarith
    calc ∑ e', ((if G.src e' = Fin.last n then (1 : ℝ) else 0)
          - (if G.tgt e' = Fin.last n then 1 else 0)) * y e'
        = -∑ e', ∑ v, G.incidence e' v * y e' := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [h e', neg_mul, Finset.sum_mul]
      _ = -∑ v, ∑ e', G.incidence e' v * y e' := by rw [Finset.sum_comm]
      _ = -∑ v, F (lam v a) := by simp only [hdiv]
  rw [Fin.sum_univ_castSucc] at hmax
  have hdiv' : ∀ v : Fin n, ∑ e', ((if G.src e' = Fin.castSucc v then (1 : ℝ) else 0)
      - (if G.tgt e' = Fin.castSucc v then 1 else 0)) * y e' = F (lam v a) := hdiv
  simp only [hdiv', hlast] at hmax
  have hb1 : ∑ v, |F (lam v a)| ≤ ∑ v, ‖lam v a‖ := Finset.sum_le_sum fun v _ => hF _
  have hb2 : |-∑ v, F (lam v a)| ≤ ∑ v, ‖lam v a‖ := by
    rw [abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hb1
  have hye : y e = F (yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))) := by
    rw [hy]
  rw [← hye]
  linarith

/-- **The currents of a solution of Kirchhoff's equations are bounded by the momenta**,
uniformly in the Schwinger times. -/
theorem Graph.norm_yCoord_le_of_kirchhoff (G : Graph (n + 1) m) (lam : Fin n → Fin H → ℂ)
    {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) (x₀ : Fin n → Space H T)
    (hk : ∀ v a, G.shiftFun v a ((x₀, t) : GraphSpace n m H T) = lam v a) (e : Fin m)
    (a : Fin H) :
    ‖yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T))‖ ≤ 4 * ∑ v, ‖lam v a‖ := by
  have hre := G.abs_apply_yCoord_le lam ht x₀ hk Complex.reLm
    (fun w => Complex.abs_re_le_norm w) e a
  have him := G.abs_apply_yCoord_le lam ht x₀ hk Complex.imLm
    (fun w => Complex.abs_im_le_norm w) e a
  have h := Complex.norm_le_abs_re_add_abs_im
    (yCoord a (G.anchoredEdgeMap e ((x₀, t) : GraphSpace n m H T)))
  simp only [Complex.reLm_coe, Complex.imLm_coe] at hre him
  linarith

end HTProof

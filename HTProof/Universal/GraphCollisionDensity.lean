module

public import HTProof.Universal.GraphCollision
public import HTProof.Universal.GraphScalarCollision

/-!
# The small-scale face density

Layer U, statement U8(d). For a Laman graph the factors of the Schwinger times
cancel the two Jacobians, one from the relative positions, the other from the
face. This gives a finite sum of integrated holomorphic jets at fixed ratios.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory Filter Topology

variable {n m H T k : ℕ}

/-- All `y` factors of a slot term, enumerated as a word for `edgeJet`. -/
noncomputable def slotWord (D : Finset (Slot m H T)) (q : Fin k → Fin m × Fin H) :
    Fin (yLabels D k).card → Fin m × Fin H :=
  fun i => Sum.elim id q ((yLabels D k).equivFin.symm i)

/-- Scale the numerical factor of a term with `m` time slots and `n` relative
differentials in each direction. -/
theorem slotWeight_scale (D : Finset (Slot (m + 1) H T)) (hD : D.card = m)
    (hs : ∀ c, (Dᶜ.filter fun i => i.2 = c).card = n)
    (t : Fin (m + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ 2) ^ m * (r : ℂ) ^ (n * (2 * H + T)) * slotWeight D (r ^ 2 • t) =
      slotWeight D t := by
  classical
  let p : Fin H ⊕ Fin T → ℂ := Sum.elim (fun _ => (r : ℂ) ^ 2) (fun _ => (r : ℂ))
  let b := fun i : Slot (m + 1) H T => if i ∈ D then (r : ℂ) ^ 2 else p i.2
  have hp : ∏ i ∈ Dᶜ, p i.2 = (r : ℂ) ^ (n * (2 * H + T)) := by
    rw [← Finset.prod_fiberwise Dᶜ Prod.snd]
    have hf (c : Fin H ⊕ Fin T) : ∏ i ∈ Dᶜ.filter (fun i => i.2 = c), p i.2 = p c ^ n := by
      rw [Finset.prod_congr rfl (g := fun _ => p c)
        (fun i hi => congrArg p (Finset.mem_filter.mp hi).2), Finset.prod_const, hs]
    simp only [hf, Fintype.prod_sum_type, p, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hb : ∏ i, b i = ((r : ℂ) ^ 2) ^ m * (r : ℂ) ^ (n * (2 * H + T)) := by
    rw [← Finset.prod_mul_prod_compl D]
    have h1 : ∏ i ∈ D, b i = ((r : ℂ) ^ 2) ^ m := by
      rw [Finset.prod_congr rfl (g := fun _ => (r : ℂ) ^ 2)
        (fun i hi => ite_eq_left hi), Finset.prod_const, hD]
    rw [h1, ← hp]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi))
  rw [← hb, slotWeight, slotWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨e, c⟩ := i
  cases c <;> simp only [b, p, slotNum, slotScale, Pi.smul_apply, smul_eq_mul,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_pow, Sum.elim_inl, Sum.elim_inr, mul_inv_rev] <;>
    split_ifs <;> field_simp

section

variable (G : Graph (n + 1) m)
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)} {t : Fin m → ℝ}

theorem Graph.coeff_wD_eq_testMoments (hG : G.Connected) (ha : IsTestData a)
    (q : Fin k → Fin m × Fin H) (ht : ∀ e, 0 < t e) (K : Finset (Fin m)) :
    Grassmann.coeff K (G.wD a q t) =
      ∑ I, ∑ D : Finset (Slot m H T),
        (-1) ^ k * (G.lift.slotConst (testFunctional K I) D * slotWeight D t) *
          G.testMoment (Form.coeff I a) (slotWord D q) (realPart D) t := by
  obtain ⟨v, hv⟩ := ha.exists_enveloped
  rw [G.wD_eq_wA, G.lift.coeff_wA_eq_sum K q ht (fun I => G.lift_tame hG ht (hv I))]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun D _ => ?_
  unfold Graph.testMoment
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [G.lift.ysProd_eq_univ (yLabels D k)]
  rfl

end

variable (G : Graph (n + 1) (m + 1))
  {a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T)}
  {t : Fin (m + 1) → ℝ} {B : Fin (m + 1) → Fin n → ℂ}

/-- The unsigned time coefficient of the collision at fixed ratios. The choice of
an order on the labels in each term is the one used in `coeff_wD_eq_testMoments`. -/
noncomputable def Graph.collisionCoeff
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1))
    (t : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Fin n → ℂ) : ℂ :=
  ∑ I, ∑ D : Finset (Slot (m + 1) H T),
    (-1) ^ k * (G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D * slotWeight D t) *
      (edgeJet B _ (slotWord D q) (Form.coeff I a) * G.sMoment H (realPart D) t)

theorem Graph.tendsto_coeff_wD_sq (hG : G.Connected) (ha : IsTestData a) (hl : G.Laman H T)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1)) (ht : ∀ j, 0 < t j)
    (hB : G.IsResponse t B) :
    Tendsto (fun r : ℝ => (r ^ 2) ^ m • Grassmann.coeff (Finset.univ.erase e)
      (G.wD a q (r ^ 2 • t))) (𝓝[>] 0) (𝓝 (G.collisionCoeff a q e t B)) := by
  obtain ⟨v, hv⟩ := ha.exists_enveloped
  refine Tendsto.congr' (f₁ := fun r : ℝ =>
    ∑ I, ∑ D : Finset (Slot (m + 1) H T), (r ^ 2) ^ m •
      ((-1) ^ k * (G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D *
        slotWeight D (r ^ 2 • t)) * G.testMoment (Form.coeff I a) (slotWord D q)
          (realPart D) (r ^ 2 • t))) (eventually_nhdsWithin_of_forall fun r hr => ?_) ?_
  · have hp : ∀ j, 0 < (r ^ 2 • t) j := fun j => mul_pos (pow_pos hr _) (ht j)
    simp only [G.coeff_wD_eq_testMoments hG ha q hp, Finset.smul_sum]
  unfold Graph.collisionCoeff
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun D _ => ?_
  by_cases hD : G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D = 0
  · simp only [hD, zero_mul, mul_zero, smul_zero]
    exact tendsto_const_nhds
  have h := (G.tendsto_testMoment hG ht hB (hv I) (slotWord D q) (realPart D)).const_mul
    ((-1 : ℂ) ^ k * (G.lift.slotConst (testFunctional (Finset.univ.erase e) I) D *
      slotWeight D t))
  refine h.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  rw [← slotWeight_scale D (G.lift_slot_card e I D hD) (G.lift_slot_saturation hl e I D hD)
    t (show 0 < r from hr)]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
  field_simp

theorem Graph.tendsto_coeff_wD_laman (hG : G.Connected) (ha : IsTestData a) (hl : G.Laman H T)
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1)) (ht : ∀ j, 0 < t j)
    (hB : G.IsResponse t B) :
    Tendsto (fun L : ℝ => L ^ m • Grassmann.coeff (Finset.univ.erase e)
      (G.wD a q (L • t))) (𝓝[>] 0) (𝓝 (G.collisionCoeff a q e t B)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx =>
      Real.sqrt_pos.mpr hx⟩
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ((G.tendsto_coeff_wD_sq hG ha hl q e ht hB).comp hs).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [Function.comp_apply, Real.sq_sqrt (show 0 < L from hL).le]

/-- The signed limit density on the marked face. -/
noncomputable def Graph.collisionDensity
    (a : Form (Fin (n + 1) → Space H T) (PosDir (n + 1) H T))
    (q : Fin k → Fin (m + 1) × Fin H) (e : Fin (m + 1)) (u : Fin m → ℝ) : ℂ :=
  (-1 : ℂ) ^ e.val * G.collisionCoeff a q e (faceTimes e u)
    (Classical.epsilon (G.IsResponse (faceTimes e u)))

theorem Graph.tendsto_upperDensity_laman (hG : G.Connected) (ha : IsTestData a)
    (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (m + 1)) (u : Fin m → ℝ) (hu : u ∈ timeCube m) :
    Tendsto (fun L => G.upperDensity a q L e u) (𝓝[>] 0)
      (𝓝 (G.collisionDensity a q e u)) := by
  have ht := faceTimes_pos e hu
  have hB := Classical.epsilon_spec (G.exists_response hG ht)
  simp only [Graph.upperDensity, insertNth_scale, Grassmann.coeff_univ_θ_mul_eq,
    ← mul_smul_comm, Graph.collisionDensity]
  exact (G.tendsto_coeff_wD_laman hG ha hl q e ht hB).const_mul _

theorem Graph.integrableOn_collisionDensity (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H)
    (e : Fin (m + 1)) : IntegrableOn (G.collisionDensity a q e) (timeCube m) :=
  G.integrableOn_of_upperDensity hG hd ha hl q e _ (G.tendsto_upperDensity_laman hG ha hl q e)

/-- **The whole-graph collision for a Laman graph.** First remove the lower
cutoff in the sum, then send the upper time to zero. The answer only involves
the integrated holomorphic jets on the diagonal and anchored Gaussian moments. -/
theorem Graph.tendsto_lowerFlux_laman (hG : G.Connected) (hd : 0 < H + T)
    (ha : IsTestData a) (hl : G.Laman H T) (q : Fin k → Fin (m + 1) × Fin H) :
    Tendsto (G.lowerFlux a q) (𝓝[>] 0)
      (𝓝 (∑ e, ∫ u in timeCube m, G.collisionDensity a q e u)) :=
  G.tendsto_lowerFlux_of_upper hG hd ha q (p := fun e =>
    ∫ u in timeCube m, G.collisionDensity a q e u) fun e =>
      G.tendsto_upperFace_of_density hG hd ha hl q e _ (G.tendsto_upperDensity_laman hG ha hl q e)

end HTProof

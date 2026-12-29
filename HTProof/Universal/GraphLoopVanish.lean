module

public import HTProof.Universal.GraphConverge
public import HTProof.Universal.GraphMomentum
public import HTProof.Universal.GraphPlaneCurrent

/-!
# No loops with two topological directions

Layer U of `SPEC.md`, statement U6. No field appears here.

`Graph.omegaD_loop`: if there are at least two topological directions, `ω_Γ` and all its derivatives
in the shifts vanish at positive Schwinger times for every connected graph with a loop, at all
momenta and shifts. So the weights of these graphs vanish (`Graph.I_loop`). This is the
non-renormalization theorem of Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Mismatching Twists and a
Non-Renormalization Theorem"), who derive it by comparing different twists, after a suggestion of K.
Costello. Wang–Williams (arXiv:2407.08667v3, Proposition 3.26) prove it for Laman graphs. For
`H = 0` it is due to Kontsevich (q-alg/9709040, section 6.6 for `T = 2`, and Remark 6.6.2 with the
reference there for `T ≥ 3`). The identity `α_Γ ∧ α_Γ = 0` for the product of two topological
factors and every graph with a loop was found in examples by Budzik–Gaiotto–Kulp–Wu–Yu
(arXiv:2207.14321) and conjectured by Gaiotto–Kulp–Wu. It is Lemma 3.24 of Wang–Williams, and it is
proved independently by Balduf–Gaiotto (arXiv:2408.03192). For the Pfaffian form, which is `α_Γ` up
to a factor (Balduf–Hu, arXiv:2503.09558), it is due to Brown–Hu–Panzer (arXiv:2406.12734, Lemma
2.2). The proof here is different.

In momentum variables the one-forms `ds_e` of a topological direction become
`(dx_e - (i/2) p_e dt_e) / √t_e`, where `p` is a flow without sources. For two such directions,
with flows `p` and `p'`, one has `∑_e p'_e (dx_e - (i/2) p_e dt_e) =
∑_e p_e (dx'_e - (i/2) p'_e dt_e)`, because `∑_e p'_e dx_e = 0 = ∑_e p_e dx'_e`. The one-forms
are therefore linearly dependent and their product is zero, before any integration.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory

variable {n m H T k : ℕ} (G : Graph (n + 1) m)

/-- The position differentials along the edges, summed against a flow without sources. -/
theorem sum_flow_posE {r : Fin m → ℂ} (hr : ∀ v, ∑ e, (G.incidence e v : ℂ) * r e = 0)
    (c : Fin H ⊕ Fin T) :
    ∑ e, r e • G.posE e c = (0 : GraphDir n m H T → ℂ) := by
  simp only [posE, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  rw [show ∑ e, r e * (G.incidence e v : ℂ) = 0 by simpa only [mul_comm] using hr v, zero_smul]

/-- A product over all slots vanishes if the vectors are linearly dependent. -/
theorem prod_slots_eq_zero {v : Slot m H T → GraphDir n m H T → ℂ} {g : Slot m H T → ℂ}
    (hg : ∃ i, g i ≠ 0) (h : ∑ i, g i • v i = 0) :
    ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ (v i)).prod = 0 := by
  have hl := Grassmann.prod_map_ι_eq_zero ((slotList m H T).map v) (fun hi => by
    let f := (slotList_nodup (m := m) (H := H) (T := T)).getEquivOfForallMemList _ mem_slotList
    have hv : LinearIndependent ℂ v := by
      rw [← linearIndependent_equiv f]
      let c : Fin (slotList m H T).length ≃ Fin ((slotList m H T).map v).length :=
        finCongr (List.length_map v).symm
      have hc := (linearIndependent_equiv c).mpr hi
      convert hc using 1
      funext i
      simp [f, c]
    obtain ⟨i, hi⟩ := hg
    exact hi (Fintype.linearIndependent_iff.mp hv g h i))
  rwa [List.map_map] at hl

/-- Two flows without sources make the one-forms of two topological directions dependent. -/
theorem prod_flow_eq_zero (hl : n < m) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    {b₀ b₁ : Fin T} (hb : b₀ ≠ b₁) (f : Slot m H T → ℂ) (p : Fin m → Fin T → ℂ)
    (hp : ∀ v b, ∑ e, (G.incidence e v : ℂ) * p e b = 0)
    (hf : ∀ e b, f (e, Sum.inr b) = Complex.I * ((Real.sqrt (t e) : ℂ) * p e b)) :
    ((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ
      (slotScale i t • G.posE i.1 i.2 + (slotNum i t * f i) • timeVec i.1 :
        GraphDir n m H T → ℂ)).prod = 0 := by
  have hq (e : Fin m) : ((Real.sqrt (t e) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ht e)).ne'
  have hs (e : Fin m) : ((t e : ℝ) : ℂ) = (Real.sqrt (t e) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (ht e).le]
  -- the relation given by two flows
  have key (r₀ r₁ : Fin m → ℂ) (h₀ : ∀ v, ∑ e, (G.incidence e v : ℂ) * r₀ e = 0)
      (h₁ : ∀ v, ∑ e, (G.incidence e v : ℂ) * r₁ e = 0)
      (hr : ∀ e, r₀ e * p e b₀ + r₁ e * p e b₁ = 0) :
      let g : Slot m H T → ℂ := fun i => match i.2 with
        | Sum.inl _ => 0
        | Sum.inr b => (Real.sqrt (t i.1) : ℂ) *
            ((if b = b₀ then r₀ i.1 else 0) + if b = b₁ then r₁ i.1 else 0)
      ∑ i, g i • (slotScale i t • G.posE i.1 i.2 + (slotNum i t * f i) • timeVec i.1 :
        GraphDir n m H T → ℂ) = 0 := by
    intro g
    rw [Fintype.sum_prod_type]
    have he (e : Fin m) : ∑ c, g (e, c) • (slotScale (e, c) t • G.posE e c +
        (slotNum (e, c) t * f (e, c)) • timeVec e : GraphDir n m H T → ℂ) =
        r₀ e • G.posE e (Sum.inr b₀) + r₁ e • G.posE e (Sum.inr b₁) := by
      rw [Fintype.sum_sum_type]
      simp only [g, zero_smul, Finset.sum_const_zero, zero_add]
      rw [← Finset.sum_subset (Finset.subset_univ ({b₀, b₁} : Finset (Fin T))) (fun b _ hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2]), Finset.sum_pair hb]
      simp only [↓reduceIte, hb, hb.symm, add_zero, zero_add, hf, slotScale, slotNum]
      have hx (r x : ℂ) (a b : GraphDir n m H T → ℂ) :
          ((Real.sqrt (t e) : ℂ) * r) • ((((Real.sqrt (t e))⁻¹ : ℝ) : ℂ) • a +
            (-(2 * ((t e : ℝ) : ℂ))⁻¹ * (Complex.I * ((Real.sqrt (t e) : ℂ) * x))) • b) =
          r • a + (-(Complex.I / 2) * (r * x)) • b := by
        rw [smul_add, smul_smul, smul_smul]
        congr 2
        · push_cast
          field_simp [hq e]
        · rw [hs]
          field_simp [hq e]
      rw [hx, hx]
      have hz : (-(Complex.I / 2) * (r₀ e * p e b₀)) + (-(Complex.I / 2) * (r₁ e * p e b₁)) = 0 := by
        linear_combination (-(Complex.I / 2)) * hr e
      rw [add_add_add_comm, ← add_smul, hz, zero_smul, add_zero]
    simp only [he, Finset.sum_add_distrib, G.sum_flow_posE h₀, G.sum_flow_posE h₁, add_zero]
  by_cases hz : ∃ e, p e b₀ ≠ 0 ∨ p e b₁ ≠ 0
  · refine prod_slots_eq_zero ?_ (key (fun e => p e b₁) (fun e => -p e b₀) (fun v => hp v b₁)
      (fun v => by simpa using hp v b₀) fun e => by ring)
    obtain ⟨e, h | h⟩ := hz
    · exact ⟨(e, Sum.inr b₁), by simpa [hb.symm, hq e] using h⟩
    · exact ⟨(e, Sum.inr b₀), by simpa [hb, hq e] using h⟩
  · push Not at hz
    let D : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun r v => ∑ e, (G.incidence e v : ℂ) * r e
        map_add' := fun r s => funext fun v => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c r => funext fun v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring }
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := D) (by simpa using hl))
    obtain ⟨e, he⟩ := Function.ne_iff.mp hr0
    refine prod_slots_eq_zero ⟨(e, Sum.inr b₀), by simpa [hb, hq e] using he⟩
      (key r 0 (fun v => congrFun (LinearMap.mem_ker.mp hr) v) (by simp) fun e => by
        simp [(hz e).1])

/-- The expansion over the slots which carry a `dt`, for arbitrary values of the functions of
the slots. -/
theorem apply_prod_slots (l : Grassmann (GraphDir n m H T) →ₗ[ℂ] ℂ) (f : Slot m H T → ℂ)
    (t : Fin m → ℝ) :
    ∑ D : Finset (Slot m H T), G.slotConst l D * slotWeight D t *
        ((∏ j ∈ holPart D, f (j.1, Sum.inl j.2)) * ∏ j ∈ realPart D, f (j.1, Sum.inr j.2)) =
      l (((slotList m H T).map fun i => ExteriorAlgebra.ι ℂ
        (slotScale i t • G.posE i.1 i.2 + (slotNum i t * f i) • timeVec i.1 :
          GraphDir n m H T → ℂ)).prod) := by
  classical
  simp only [map_add, map_smul]
  rw [prod_map_add_eq_sum (slotList m H T) slotList_nodup, slotList_toFinset,
    Finset.powerset_univ, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have hterm : ((slotList m H T).map fun i =>
        if i ∈ D then (slotNum i t * f i) •
            ExteriorAlgebra.ι ℂ (timeVec i.1 : GraphDir n m H T → ℂ)
          else slotScale i t • ExteriorAlgebra.ι ℂ (G.posE i.1 i.2))
      = (slotList m H T).map fun i => (if i ∈ D then slotNum i t * f i else slotScale i t)
          • ExteriorAlgebra.ι ℂ
            (if i ∈ D then (timeVec i.1 : GraphDir n m H T → ℂ) else G.posE i.1 i.2) :=
    List.map_congr_left fun i _ => by split_ifs <;> rfl
  rw [hterm, prod_map_smul, map_smul, smul_eq_mul, ← List.prod_toFinset _ slotList_nodup,
    slotList_toFinset, ← prod_slot_eq D f, slotWeight]
  have h1 : ∏ i ∈ D, f i = ∏ i : Slot m H T, if i ∈ D then f i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

variable {G}

/-- **No loops with two topological directions.** At positive Schwinger times `ω_Γ` and its
derivatives in the shifts vanish for a connected graph with more edges than a tree. -/
theorem omegaD_loop (hG : G.Connected) (hT : 2 ≤ T) (hl : n < m) (lam : Fin n → Fin H → ℂ)
    (z : Fin m → Fin H → ℂ) (q : Fin k → Fin m × Fin H) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e) :
    G.omegaD T lam z q t = 0 := by
  refine (Grassmann.monomial (J := Fin m)).ext_elem fun K => ?_
  change Grassmann.coeff K _ = Grassmann.coeff K 0
  obtain ⟨B, hB⟩ := G.exists_response hG ht
  obtain ⟨R, hR, hM⟩ := sMoment_flow (H := H) (T := T) hG ht
  let N := flowMoment (T := T) R t ∅
  have hN : N ≠ 0 := flowMoment_ne_zero ht R
  let l := Grassmann.coeff K ∘ₗ fibreMap n m H T
  let J := edgeCurrent B lam
  let f : (Fin m → Space 0 T) → Slot m H T → ℂ := fun x i => match i.2 with
    | Sum.inl a => J i.1 a
    | Sum.inr b => flowCoordinate R t x (i.1, b)
  let W : (Fin m → Space 0 T) → ℂ := fun x =>
    (star m).anchoredWeight 0 0 ((x, t) : GraphSpace m m 0 T)
  have hz (x : Fin m → Space 0 T) :
      ∑ D : Finset (Slot m H T), G.slotConst l D * slotWeight D t *
        (currentProduct D J * ∏ j ∈ realPart D, flowCoordinate R t x j) = 0 := by
    have h := G.apply_prod_slots l (f x) t
    rw [G.prod_flow_eq_zero hl ht (b₀ := ⟨0, by omega⟩) (b₁ := ⟨1, by omega⟩)
      (by simp) (f x) (fun e b => (flow R x e b : ℂ)) (fun v b => by
        simp only [flow, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        rw [Complex.ofReal_eq_zero]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul, hR, zero_mul])
      (fun e b => by simp [f, flowCoordinate]), map_zero] at h
    exact h
  have hs : (∑ D : Finset (Slot m H T), G.slotConst l D * slotWeight D t *
      (currentProduct D J * G.sMoment H (realPart D) t)) * N = 0 := by
    calc
      _ = ∑ D : Finset (Slot m H T), (G.slotConst l D * slotWeight D t * currentProduct D J *
            G.sMoment H (∅ : Finset (Fin m × Fin T)) t) * flowMoment R t (realPart D) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D _ => ?_
        linear_combination (G.slotConst l D * slotWeight D t * currentProduct D J) *
          hM (realPart D)
      _ = ∫ x, ∑ D : Finset (Slot m H T), (G.slotConst l D * slotWeight D t *
            currentProduct D J * G.sMoment H (∅ : Finset (Fin m × Fin T)) t) *
              ((∏ j ∈ realPart D, flowCoordinate R t x j) * W x) := by
        rw [integral_finsetSum _ fun D _ => (integrable_flow ht R _).const_mul _]
        exact Finset.sum_congr rfl fun D _ => (integral_const_mul _ _).symm
      _ = 0 := by
        refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
        have h := congrArg (· * (G.sMoment H (∅ : Finset (Fin m × Fin T)) t * W x)) (hz x)
        simp only [Finset.sum_mul, zero_mul] at h
        rw [Pi.zero_apply, ← h]
        exact Finset.sum_congr rfl fun D _ => by ring
  rw [G.coeff_omegaD_response hG K lam z q ht hB, map_zero]
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hs).resolve_right hN)

/-- The weight of a connected graph with a loop vanishes for two topological directions. -/
theorem I_loop {F : Graph (n + 1) (m + 1)} (hF : F.Connected) (hT : 2 ≤ T) (hl : n < m + 1)
    (lam : Fin n → Fin H → ℂ) (z : Fin (m + 1) → Fin H → ℂ)
    (q : Fin k → Fin (m + 1) × Fin H) : F.I T lam z q = 0 := by
  unfold Graph.I
  refine Finset.sum_eq_zero fun e _ => setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [Graph.faceDensity, omegaD_loop hF hT hl lam z q (faceTimes_pos e hs), mul_zero, map_zero]

end HTProof.Graph

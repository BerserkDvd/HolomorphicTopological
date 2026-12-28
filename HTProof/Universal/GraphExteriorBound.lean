module

public import HTProof.Universal.GraphCritical
public import HTProof.Analysis.BoxSlices

/-!
# Absolute bounds up to an exterior collision

Layer U, statements U7 and U8(d). If the inner set is maximal tight, every
strictly larger prefix has strict rank. Thus the marked bound gains a
square root of each exterior time as well as of each inner ratio.
-/

@[expose] public section

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} (G : Graph n (m + 1)) {S : Finset (Fin (m + 1))}
  {a : Form (Fin n → Space H T) (PosDir n H T)}
  {L : ℝ} {x y : Fin (m + 1) → ℝ}

theorem rankTail_of_maximal (hd : 0 < H + T) (hs : G.MaximalTight H T S)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) (hj : σ j ∉ S)
    (hsub : ∀ i, σ i ∈ S → i < j) : (G.lift.permEdges σ).RankTail (H + T) j := by
  intro N hjN hN
  by_contra! hlt
  let P := Finset.univ.filter fun i => (σ.symm i).val < N
  have hp (i) : σ i ∈ P ↔ i.val < N := by simp [P]
  have hne : P.Nonempty := ⟨σ j, (hp _).mpr hjN⟩
  have hs' : ∀ C, 2 ≤ Finset.card C → 0 ≤ (G.lift.permEdges σ).tau H T C := by
    intro C hC
    rw [Graph.tau_permEdges]
    exact G.tau_lift_nonneg hd hs.1 C hC
  have hc := G.critical_of_prefix hd hs.1 hne σ N hp
    (((G.lift.permEdges σ).rank_and_critical hs' N (by omega) hN).2 hd hlt)
  obtain ⟨D,hD,hτ,hP,_⟩ := hc
  refine hj (hs.2.2.2 D hD hτ (fun i hi => hP ?_) (hP ((hp _).mpr hjN)))
  obtain ⟨l,rfl⟩ := σ.surjective i
  exact (hp _).mpr (lt_trans (show l.val < j.val from hsub l hi) hjN)

theorem exterior_bound (hg : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (hs : G.MaximalTight H T S)
    (e : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Fin (m + 1) → ℝ), (∀ i, 0 < t i) → (∀ i, t i ≤ L) →
      ∀ j ∉ S, (∀ i ∈ S, t i < t j) →
        ‖Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD a q t)‖ *
          (∏ i ∈ Finset.univ.erase e, t i) ≤ C * Real.sqrt (t j) := by
  obtain ⟨v,hv⟩ := ha.exists_enveloped
  obtain ⟨C,hc,hb⟩ := G.lift.weighted_bound_wA true (Graph.pin v) (hg.lift_append_pin v)
    (fun _ => one_pos) hv (G.tau_lift_nonneg hd hs.1) q hL e
  refine ⟨C,hc,fun t ht htop j hj hsep => ?_⟩
  let σ := Tuple.sort t
  have hm : Monotone (t ∘ σ) := Tuple.monotone_sort t
  have hr := G.rankTail_of_maximal hd hs σ (σ.symm j) (by simpa using hj)
    (fun i hi => hm.reflect_lt (by simpa using (hsep (σ i) hi)))
  have h := hb t ht htop σ hm (σ.symm j) hr
  simp only [Grassmann.coeff_univ_θ_mul_eq, G.wD_eq_wA, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  simp only [timeWeight, ↓reduceIte, Function.comp_apply, σ.apply_symm_apply] at h
  rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr (ht _)), mul_right_comm C] at h
  exact le_of_mul_le_mul_right h (Real.sqrt_pos.mpr (ht _))

end HTProof.Graph

namespace HTProof.BoxTrace

open Complex MeasureTheory Filter Topology

variable {m : ℕ} {S : Finset (Fin (m + 1))} {L : ℝ}

/-- Gain of a square root of each exterior time separated from the inner ones. -/
def ExteriorBound (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (S : Finset (Fin (m + 1))) (L : ℝ) (e : Fin (m + 1)) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ r, 0 < r → r ≤ L → ∀ v ∈ cube (Fin m) L,
    ∀ j ∉ S, (∀ i ∈ S, e.insertNth (α := fun _ => ℝ) r v i < e.insertNth (α := fun _ => ℝ) r v j) →
      ‖F e r v‖ * (∏ i, v i) ≤ D * Real.sqrt (e.insertNth (α := fun _ => ℝ) r v j)

/-- A single majorant works for all lower bounds on the exterior times,
provided only that they are above the collision scale. -/
theorem maximal_ray_bound (F : Fin (m + 1) → ℝ → (Fin m → ℝ) → ℂ)
    (hL : 0 < L) (e : ↥S) (hm : MarkedBound F L) (he : ExteriorBound F S L e.val) :
    ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (cube _ (max L 1)) ∧
      ∀ x y, Valid L x y → zeros x = S → ∀ r : ℝ, 0 < r → r ≤ L →
        (∀ i ∉ S, r ≤ x i) → ∀ u ∈ ratios x y e.val,
          ‖ray F x e.val r u‖ ≤ B u := by
  obtain ⟨C,hC,hb⟩ := hm e.val
  obtain ⟨D,hD,hd'⟩ := he
  let ρ := (-1 : ℝ) + 1 / (2 * ((m : ℝ) + 1))
  have hρ : -1 < ρ := lt_add_of_pos_right _ (by positivity)
  refine ⟨fun u => max C D * ∏ j, u j ^ ρ,
    (integrableOn_prod_rpow_Ioc m hρ (hL.le.trans (le_max_left L 1))).const_mul _,
    fun x y hv hx r hr hrL hlow u hu => ?_⟩
  let v := rescale (x ∘ e.val.succAbove) r u
  let t := Fin.insertNth (α := fun _ => ℝ) e.val r v
  let U := Fin.insertNth (α := fun _ => ℝ) e.val 1 u
  have hU : ∀ i, 0 < U i :=
    insertNth_pos _ one_pos fun j => (ratios_subset hv e.val hu j (Set.mem_univ _)).1
  have hv' : v ∈ cube (Fin m) L := rescale_mem hv hr hrL hu
  have hz (i) : x i = 0 ↔ i ∈ S := by rw [← hx, mem_zeros]
  have hin (i) (hi : i ∈ S) : t i = r * U i ∧ U i ≤ 1 := by
    by_cases he : i = e.val
    · simp [he,t,U]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    have h := (hu j (Set.mem_univ _)).2
    simp only [shrink, Function.comp_apply, (hz _).mpr hi, ↓reduceIte] at h
    simp [t,U,v,rescale,factor,(hz _).mpr hi,h]
  have hp : ∏ i, U i = ∏ j, u j := by
    rw [Fin.prod_univ_succAbove _ e.val]
    simp only [U, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, one_mul]
  have hbound (i) : ‖ray F x e.val r u‖ * (∏ j, U j) ≤
      max C D * Real.sqrt (U i) := by
    rw [hp, norm_ray_prod _ _ _ hr]
    by_cases hi : i ∈ S
    · have h := hb r hr hrL v hv' i
      change _ ≤ C * Real.sqrt (t i) at h
      rw [(hin i hi).1, Real.sqrt_mul hr.le, ← mul_assoc, mul_right_comm C] at h
      exact (le_of_mul_le_mul_right h (Real.sqrt_pos.mpr hr)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C D) (Real.sqrt_nonneg _))
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ e.val from fun h => hi (h ▸ e.prop))
    have hne := mt (hz _).mp hi
    have heq : t (e.val.succAbove j) = U (e.val.succAbove j) := by
      simp [t,U,v,rescale,factor,hne]
    have hlo : r < t (e.val.succAbove j) := by
      rw [heq, show U (e.val.succAbove j) = u j from Fin.insertNth_apply_succAbove _ _ _ _]
      exact (hlow _ hi).trans_lt (hu j (Set.mem_univ _)).1
    have h := hd' r hr hrL v hv' _ hi (fun l hl =>
      ((hin l hl).1.le.trans (mul_le_of_le_one_right hr.le (hin l hl).2)).trans_lt hlo)
    exact (show _ ≤ D * Real.sqrt (t (e.val.succAbove j)) from h).trans (by
      rw [heq]
      exact mul_le_mul_of_nonneg_right (le_max_right C D) (Real.sqrt_nonneg _))
  have h := le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) (hC.trans (le_max_left C D))
    U hU hbound
  rw [Fin.prod_univ_succAbove _ e.val] at h
  simpa only [U, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.one_rpow, one_mul]
    using h

end HTProof.BoxTrace

namespace HTProof.Graph

open Complex MeasureTheory Filter Topology BoxTrace

variable {n m H T k : ℕ} (G : Graph n (m + 1)) {S : Finset (Fin (m + 1))}
  {a : Form (Fin n → Space H T) (PosDir n H T)} {L : ℝ}

theorem maximal_ray_bound (hg : G.Connected) (hd : 0 < H + T) (ha : IsTestData a)
    (q : Fin k → Fin (m + 1) × Fin H) (hL : 0 < L) (hs : G.MaximalTight H T S)
    (e : ↥S) :
    ∃ B : (Fin m → ℝ) → ℝ, IntegrableOn B (cube _ (max L 1)) ∧
      ∀ x y, Valid L x y → zeros x = S → ∀ r : ℝ, 0 < r → r ≤ L →
        (∀ i ∉ S, r ≤ x i) → ∀ u ∈ ratios x y e.val,
          ‖ray (face (G.wD a q)) x e.val r u‖ ≤ B u := by
  refine BoxTrace.maximal_ray_bound _ hL e (G.bound_marked hg hd ha q hL) ?_
  obtain ⟨D,hD,h⟩ := G.exterior_bound hg hd ha q hL hs e.val
  refine ⟨D,hD,fun r hr hrL v hv j hj hsep => ?_⟩
  let t := e.val.insertNth (α := fun _ => ℝ) r v
  have ht : ∀ i, 0 < t i := insertNth_pos e.val hr fun i => (hv i (Set.mem_univ _)).1
  have htL : ∀ i, t i ≤ L := by
    rw [Fin.forall_iff_succAbove e.val]
    simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨hrL, fun i => (hv i (Set.mem_univ _)).2⟩
  simpa only [t, prod_erase_insertNth, face] using h t ht htL j hj hsep

end HTProof.Graph

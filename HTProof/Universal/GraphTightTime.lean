module

public import HTProof.Universal.GraphTestLift
public import HTProof.Analysis.CoeffHomogeneous

/-!
# Relative time differentials on a tight induced graph

Layer U, statement U8(d). For any two edges e and f in a tight set,
wedging with t_f dt_e - t_e dt_f kills the integrand. This uses the same
Euler kernel as U3, with one extra vector. It also applies in dimension one.
-/

@[expose] public section

namespace HTProof

open Complex MeasureTheory

variable {n m H T k : ℕ} {C : Finset (Fin n)} {e f : Fin m}

theorem Graph.tight_testForm (G : Graph n m) (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0)
    (he : e ∈ G.edgeList C) (hf : f ∈ G.edgeList C)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (z : Fin m → Fin H → ℂ)
    {p : GraphSpace n m H T} (hp : ∀ i, 0 < p.2 i) :
    (p.2 f : ℂ) • (Grassmann.θ (GraphDir.time e) * G.testForm a z p) =
      (p.2 e : ℂ) • (Grassmann.θ (GraphDir.time f) * G.testForm a z p) := by
  obtain ⟨W, hW, hrel, hdim⟩ := G.euler_subspace C hC
    (List.length_pos_of_mem he) p fun i _ => hp i
  let v : GraphDir n m H T → ℂ := (p.2 f : ℂ) • timeVec e - (p.2 e : ℂ) • timeVec f
  have hV : v ∈ W := hrel e he f hf
  have hcount : (C.card - 1) * (H + T) + (G.edgeList C).length =
      (H + T) * (G.edgeList C).length + 1 := by
    unfold Graph.tau at hτ
    zify [show 1 ≤ C.card by omega]
    push_cast at hτ
    linarith
  rw [hcount] at hdim
  let V := fun i => vecsAlong (graphFrame n m H T) (G.edgeMap i) p
  have hsub : (G.edgeList C).Sublist (List.finRange m) := List.filter_sublist
  have hs : (v :: (G.edgeList C).flatMap V).Sublist (v :: (List.finRange m).flatMap V) := by
    rw [List.flatMap_def, List.flatMap_def]
    exact ((hsub.map _).flatten).cons_cons _
  have hprod := Grassmann.prod_map_ι_eq_zero_of_sublist hs W (by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hV
    obtain ⟨i, hi, hwi⟩ := List.mem_flatMap.mp hw
    exact hW i hi w hwi) (by
      simpa [List.length_flatMap, V, vecsAlong_length, mul_comm] using hdim)
  rw [List.map_cons, List.prod_cons] at hprod
  have hzero : ExteriorAlgebra.ι ℂ v * G.testForm a z p = 0 := by
    rw [Graph.testForm, Pi.mul_apply, List.ofFn_eq_map, prod_propagatorAlong_apply
      _ _ _ _ (fun i _ => hp i)]
    rw [← mul_assoc, Grassmann.ι_mul, mul_assoc, mul_smul_comm, hprod, smul_zero, mul_zero]
  rw [show ExteriorAlgebra.ι ℂ v = (p.2 f : ℂ) • Grassmann.θ (GraphDir.time e) -
    (p.2 e : ℂ) • Grassmann.θ (GraphDir.time f) by
      simp only [v, map_sub, map_smul, Grassmann.θ, timeVec], sub_mul, smul_mul_assoc,
      smul_mul_assoc, sub_eq_zero] at hzero
  exact hzero

theorem time_fibre (i : Fin m) (b : Grassmann (GraphDir n m H T)) :
    Grassmann.θ i * fibreMap n m H T b =
      (-1 : ℂ) ^ ((H + T) * n) • fibreMap n m H T (Grassmann.θ (GraphDir.time i) * b) := by
  rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_θ_mul _ _ (time_notMem_posList i),
    posList_length, map_smul, map_mul, timePart_θ_time, mul_smul_comm, smul_smul, smul_smul,
    mul_assoc, mul_left_comm, ← mul_pow]
  simp

theorem marked_integral (i : Fin (m + 1))
    (b : (Fin n → Space H T) → Grassmann (Fin (m + 1))) :
    Grassmann.coeff Finset.univ (Grassmann.θ i * Grassmann.integral volume b) =
    ∫ x, Grassmann.coeff Finset.univ (Grassmann.θ i * b x) := by
  simp only [Grassmann.coeff_univ_θ_mul_eq, Grassmann.coeff_integral, integral_const_mul]

/-- The marked time coefficients agree after multiplying by the product of
the other times. No regularity of the test form is needed for this relation. -/
theorem Graph.tight_coeff (G : Graph n (m + 1)) (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0)
    {i j : Fin (m + 1)} (hi : i ∈ G.edgeList C) (hj : j ∈ G.edgeList C)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin (m + 1) × Fin H)
    {t : Fin (m + 1) → ℝ} (ht : ∀ l, 0 < t l) :
    (t j : ℂ) * Grassmann.coeff Finset.univ (Grassmann.θ i * G.wD a q t) =
      (t i : ℂ) * Grassmann.coeff Finset.univ (Grassmann.θ j * G.wD a q t) := by
  rw [Graph.wD, fibreIntegral_eq_fibre, Form.fibre, marked_integral, marked_integral,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h := G.tight_testForm hC hτ hi hj a 0 (p := (x,t)) ht
  dsimp only at h ⊢
  simp only [time_fibre, mul_smul_comm, map_smul, smul_eq_mul]
  have h' := congrArg (Grassmann.coeff Finset.univ ∘ fibreMap n (m + 1) H T) h
  simp only [Function.comp_apply, map_smul, smul_eq_mul] at h'
  linear_combination (-1 : ℂ) ^ ((H + T) * n) *
    (∏ l, -yCoord (q l).2 (G.edgeMap (q l).1 (x,t))) * h'

theorem Graph.tight_norm (G : Graph n (m + 1)) (hC : 2 ≤ C.card) (hτ : G.tau H T C = 0)
    {i j : Fin (m + 1)} (hi : i ∈ G.edgeList C) (hj : j ∈ G.edgeList C)
    (a : Form (Fin n → Space H T) (PosDir n H T)) (q : Fin k → Fin (m + 1) × Fin H)
    {t : Fin (m + 1) → ℝ} (ht : ∀ l, 0 < t l) :
    ‖Grassmann.coeff Finset.univ (Grassmann.θ i * G.wD a q t)‖ *
        (∏ l ∈ Finset.univ.erase i, t l) =
      ‖Grassmann.coeff Finset.univ (Grassmann.θ j * G.wD a q t)‖ *
        (∏ l ∈ Finset.univ.erase j, t l) := by
  have h := congrArg norm (G.tight_coeff hC hτ hi hj a q ht)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (ht i).le,
    Real.norm_of_nonneg (ht j).le] at h
  apply mul_left_cancel₀ (mul_pos (ht i) (ht j)).ne'
  rw [show ∀ (A B : ℝ), t i * t j * (A * B) = (t j * A) * (t i * B) by intros; ring,
    Finset.mul_prod_erase _ t (Finset.mem_univ i), h,
    show ∀ (A B : ℝ), t i * t j * (A * B) = (t i * A) * (t j * B) by intros; ring,
    Finset.mul_prod_erase _ t (Finset.mem_univ j)]

end HTProof

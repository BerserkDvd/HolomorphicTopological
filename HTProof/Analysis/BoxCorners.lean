module

public import HTProof.Analysis.BoxStokes
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Stokes on all upper faces of a box

Layer A. Keep the coordinate normal to a face as a dummy variable, so
every two-face integral has just the same parametrization as a box flux.
At an upper–upper corner the two orders of the normals give opposite
integrals. For a closed form only the mixed corners remain.
-/

@[expose] public section

namespace HTProof

open MeasureTheory Function Grassmann

variable {m : ℕ}

/-- A permutation of `m + 1` elements, away from an element `e₀` and its image, is a
permutation of `m` elements. -/
theorem exists_face_perm (σ : Equiv.Perm (Fin (m + 1))) (e₀ : Fin (m + 1)) :
    ∃ τ : Equiv.Perm (Fin m), ∀ j, σ (e₀.succAbove j) = (σ e₀).succAbove (τ j) := by
  obtain ⟨s, hs⟩ : ∃ s : {e : Fin (m + 1) // e ≠ e₀} ≃ {e : Fin (m + 1) // e ≠ σ e₀},
      ∀ x, (s x).1 = σ x.1 :=
    ⟨σ.subtypeEquiv fun e => σ.injective.ne_iff.symm, fun x => rfl⟩
  refine ⟨(finSuccAboveEquiv e₀).trans (s.trans (finSuccAboveEquiv (σ e₀)).symm), fun j => ?_⟩
  have h := (finSuccAboveEquiv (σ e₀)).apply_symm_apply (s (finSuccAboveEquiv e₀ j))
  have h2 := congrArg Subtype.val h
  rw [finSuccAboveEquiv_apply, hs, finSuccAboveEquiv_apply] at h2
  exact h2.symm

namespace Form

variable {ω : Form (Fin m → ℝ) (Fin m)} {x : Fin m → ℝ}

noncomputable def onSide (ω : Form (Fin m → ℝ) (Fin m)) (i : Fin m) (L : ℝ) :
    Form (Fin m → ℝ) (Fin m) :=
  (fun _ => θ i) * (fun x => ω (update x i L))

/-- The linear map which replaces the coordinate `i` by zero. -/
noncomputable def kill (i : Fin m) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

/-- The derivative of the map which gives the coordinate `i` the fixed value `L`. -/
theorem update_deriv (i : Fin m) (L : ℝ) (x : Fin m → ℝ) :
    HasFDerivAt (fun y => update y i L) (kill i) x := by
  have he : (fun y => update y i L) = fun y => kill i y + Pi.single i L := by
    funext y j
    by_cases hj : j = i
    · subst j
      simp [kill]
    · simp [kill, hj, update_of_ne]
  rw [he]
  exact (kill i).hasFDerivAt.add_const _

/-- The vectors of the other coordinates are not changed. -/
theorem kill_single {i j : Fin m} (hij : j ≠ i) : kill i (Pi.single j 1) = Pi.single j 1 := by
  funext p
  by_cases hp : p = i
  · subst p
    simp [kill, Ne.symm hij]
  · simp [kill, hp]

theorem diffAt_onSide (i : Fin m) (L : ℝ) (h : DiffAt ω (update x i L)) :
    DiffAt (onSide ω i L) x :=
  diffAt_mul (diffAt_const _ _) fun I => by
      have hh := (h I).comp x (update_deriv i L x).differentiableAt
      exact hh

private theorem mapCoeff_update (i j : Fin m) (hij : j ≠ i) (L : ℝ)
    (h : DiffAt ω (update x i L)) :
    mapCoeff ((coordFrame (Fin m)).deriv j) (fun y => ω (update y i L)) x =
      mapCoeff ((coordFrame (Fin m)).deriv j) ω (update x i L) := by
  unfold mapCoeff ofCoeff
  refine Finset.sum_congr rfl fun I _ => ?_
  have hd := ((h I).hasFDerivAt.comp x (update_deriv i L x)).fderiv
  change ((coordFrame (Fin m)).deriv j ((coeff I ω) ∘ fun y => update y i L) x) • _ = _
  simp only [Frame.deriv, coordFrame, hd, ContinuousLinearMap.comp_apply, kill_single hij, map_zero,
    mul_zero, add_zero]

theorem d_onSide (i : Fin m) (L : ℝ) (h : DiffAt ω (update x i L)) :
    d (coordFrame (Fin m)) (onSide ω i L) x =
      -(θ i * d (coordFrame (Fin m)) ω (update x i L)) := by
  have hf : DiffAt (fun y => ω (update y i L)) x :=
    fun I => by
      have hh := (h I).comp x (update_deriv i L x).differentiableAt
      exact hh
  have hz : dOn (coordFrame (Fin m)) Finset.univ (fun _ => θ i) x = 0 := by
    simp [dOn, mapCoeff_deriv_const]
  rw [d, onSide, dOn_mul_of_ι _ _ (diffAt_const (θ i) x) hf ⟨Pi.single i 1, rfl⟩,
    hz, zero_mul, zero_sub]
  congr 1
  simp only [d, dOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp only [← mul_assoc, θ_mul_self, zero_mul]
  · rw [mapCoeff_update i j hj L h]

section Corners

variable (η : Form (Fin (m + 1) → ℝ) (Fin (m + 1))) (ε L : ℝ)

/-- Integral with the first coordinate fixed at the upper endpoint and
the second at c. Its extra factor of L - ε is the dummy interval. -/
noncomputable def corner (c : ℝ) (i j : Fin (m + 1)) : ℂ :=
  ∫ u in Set.Icc (fun _ : Fin m => ε) (fun _ => L),
    Grassmann.coeff Finset.univ (θ j * onSide η i L (j.insertNth c u))

theorem corner_swap (i j : Fin (m + 1)) :
    η.corner ε L L i j = -η.corner ε L L j i := by
  obtain ⟨τ,hτ⟩ := exists_face_perm (Equiv.swap j i) j
  rw [Equiv.swap_apply_left] at hτ
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) τ
  have hφ (u : Fin m → ℝ) (k : Fin m) : φ u (τ k) = u k :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin m => ℝ) τ u k
  have he (u : Fin m → ℝ) :
      update (j.insertNth (α := fun _ => ℝ) L u) i L =
        update (i.insertNth (α := fun _ => ℝ) L (φ u)) j L := by
    funext v
    by_cases hv : v = j
    · subst v
      by_cases h : j = i
      · subst i
        simp
      rw [update_of_ne h, Fin.insertNth_apply_same, update_self]
    by_cases hw : v = i
    · subst v
      rw [update_self, update_of_ne hv, Fin.insertNth_apply_same]
    rw [update_of_ne hw, update_of_ne hv]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hv
    have h := hτ k
    rw [Equiv.swap_apply_of_ne_of_ne hv hw] at h
    rw [Fin.insertNth_apply_succAbove, h, Fin.insertNth_apply_succAbove, hφ]
  let B := Set.Icc (fun _ : Fin m => ε) (fun _ => L)
  have hpre : φ ⁻¹' B = B := by
    ext u
    constructor
    · intro hu
      exact ⟨fun k => (hφ u k) ▸ hu.1 (τ k), fun k => (hφ u k) ▸ hu.2 (τ k)⟩
    · intro hu
      have hx (v) : ε ≤ φ u v ∧ φ u v ≤ L := by
        obtain ⟨k,rfl⟩ := τ.surjective v
        rw [hφ]
        exact ⟨hu.1 k,hu.2 k⟩
      exact ⟨fun k => (hx k).1, fun k => (hx k).2⟩
  have hmp : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) τ
  have hint := hmp.setIntegral_preimage_emb φ.measurableEmbedding
    (fun u => Grassmann.coeff Finset.univ (θ i * onSide η j L (i.insertNth L u))) B
  rw [hpre] at hint
  unfold corner
  rw [← hint, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  simp only [onSide, Pi.mul_apply, he, ← mul_assoc]
  rw [θ_mul_θ_comm, neg_mul, map_neg]

theorem sum_corner_upper : ∑ i, ∑ j, η.corner ε L L i j = 0 := by
  have h : (∑ i, ∑ j, η.corner ε L L i j) = -∑ i, ∑ j, η.corner ε L L i j := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => η.corner_swap ε L i j
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∑ i, ∑ j, η.corner ε L L i j) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two_ne_zero

/-- Stokes on the union of the upper faces. The sum of the mixed
corners of a closed form vanishes before removing either cutoff. -/
theorem sum_corner_lower (hle : ε ≤ L)
    (hdiff : ∀ t ∈ Set.Icc (fun _ => ε) (fun _ => L), DiffAt η t)
    (hd : ∀ t ∈ Set.Icc (fun _ => ε) (fun _ => L), d (coordFrame _) η t = 0) :
    ∑ i, ∑ j, η.corner ε L ε i j = 0 := by
  let B := Set.Icc (fun _ : Fin (m + 1) => ε) (fun _ => L)
  have hu (i) (t) (ht : t ∈ B) : update t i L ∈ B := by
    constructor
    · intro j
      by_cases h : j = i
      · subst j
        rw [update_self]
        exact hle
      rw [update_of_ne h]
      exact ht.1 _
    · intro j
      by_cases h : j = i
      · subst j
        rw [update_self]
      rw [update_of_ne h]
      exact ht.2 _
  rw [← η.sum_corner_upper ε L]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : ∀ t ∈ B, Grassmann.coeff Finset.univ
      (d (coordFrame _) (onSide η i L) t) = 0 := by
    intro t ht
    rw [d_onSide i L (hdiff _ (hu i t ht)), hd _ (hu i t ht), mul_zero, neg_zero, map_zero]
  have hint : IntegrableOn (fun t => Grassmann.coeff Finset.univ
      (d (coordFrame _) (onSide η i L) t)) B :=
    integrableOn_zero.congr_fun (fun t ht => (hz t ht).symm) measurableSet_Icc
  have h := integral_box_d (onSide η i L) (fun _ => ε) (fun _ => L) (fun _ => hle)
    (fun t ht => diffAt_onSide i L (hdiff _ (hu i t ht))) hint
  rw [setIntegral_congr_fun measurableSet_Icc hz, integral_zero, Finset.sum_sub_distrib] at h
  exact (sub_eq_zero.mp h.symm).symm

end Corners

end Form

end HTProof

module

public import HTProof.Universal.IntrinsicWickAmplitude
public import HTProof.Analysis.OrderedIntegrals
public import HTProof.Universal.SlabIntegrals

/-!
# Mixed graphs with the propagators integrated over the times

Layer U, for section 7 of `SPEC.md`. The file `IntrinsicWickAmplitude.lean` writes the amplitude and
the anomaly of a graph with bulk and defect vertices in the order of Wick's theorem, at fixed times
of the edges. Here the integrals over the times are taken first. Each of them acts on one edge and
turns the propagator at a fixed time into the propagator `P_ε^L`.

An edge carries the propagator of the bulk or of the defect, with its holomorphic derivatives, as in
the theory without a defect (`edgeKernel`). A derivative of a defect edge normal to the defect gives
zero. With the sign `mixedOrder` the regulated amplitude is the integral over the positions

  `∫ P_1 ⋯ P_m a`   (`Diagram.mixedOrder_integral`).

With the sign `mixedMaster` the regulated anomaly is `(-1)^N` times

  `∑_e (-1)^(∑_{j<e} r_j) ∫ P_1 ⋯ K_L ⋯ P_m a + (-1)^(∑_j r_j) ∫ P_1 ⋯ P_m da`

with the heat kernel `K_L` on the edge `e` (`Diagram.mixedMaster_integral`). Here `N` is the number
of position directions and `r_j` the degree of `P_j`. The same formulas for bulk graphs are
`Wick.regulated_edges` and `Wick.defect_edges`. The integrals over the positions and the times
may be exchanged because the integrand has a joint Gaussian bound (`density_integrable`). The
integrals over the positions converge absolutely (`regulated_slab`, `Diagram.face_slab`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Grassmann
open MeasureTheory
open scoped Classical

theorem integrable_linear {J X : Type} [LinearOrder J] [Fintype J] [MeasurableSpace X]
    {μ : Measure X} (F : Grassmann J →ₗ[ℂ] ℂ) {v : X → Grassmann J}
    (hv : ∀ I, Integrable (fun x => coeff I (v x)) μ) : Integrable (fun x => F (v x)) μ := by
  have hx (x : X) : F (v x) = ∑ I, coeff I (v x) * F (monomial I) := by
    conv_lhs => rw [← monomial.sum_repr (v x)]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  simp_rw [hx]
  exact integrable_finsetSum _ fun I _ => (hv I).mul_const _

end HTProof.Grassmann

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory Set
open scoped Classical

section Kernels

variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (u : Fin k → Fin m × Fin (h+r))

/-- The letters of a word of holomorphic directions which are tangent to the defect. -/
def tangentWord (l : List (Fin (h+r))) : List (Fin h) :=
  l.filterMap (Fin.addCases some fun _ => none)

/-- The form of the edge `e` given by a form `ω` in the relative position of its ends, with the
holomorphic derivatives of the edge. A bulk edge carries the form `ω` of the bulk. A defect edge
carries the form `ω` of the defect, and a derivative normal to the defect gives zero. -/
def edgeKernel (ω : (H T : ℕ) → Form (Space H T) (HTProof.Dir H T)) (e : Fin m)
    (w : JointSpace n Dᶜ.card h t r s) : Grassmann (Dir D m h t r s) :=
  if e ∈ E then
    if ∀ i ∈ edgeWord u e, i.val < h then
      tangentTest D m h t r s
        (G.jetPull e (tangentWord (edgeWord u e)) (ω h t) (w.1 (G.src e) - w.1 (G.tgt e)))
    else 0
  else pullForm D m h t r s (G.jetPull e (edgeWord u e) (ω (h+r) (t+s))
    (merge D h t r s w (G.src e) - merge D h t r s w (G.tgt e)))

variable {D G E u}

theorem word_tangent {l : List (Fin (h+r))} (hl : ∀ i ∈ l, i.val < h) (τ : ℝ)
    {y : Space (h+r) (t+s)} {x : Space h t} (hx : ∀ a, y.1 (Fin.castAdd r a) = x.1 a) :
    heatWordFactor l τ y = heatWordFactor (tangentWord l) τ x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h1 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    induction i using Fin.addCases with
    | left a =>
      have h2 : tangentWord (Fin.castAdd r a :: l) = a :: tangentWord l := by simp [tangentWord]
      rw [h2, heatWordFactor, heatWordFactor, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons]
      change -yCoord _ (y,τ) * heatWordFactor l τ y = -yCoord _ (x,τ) * heatWordFactor _ τ x
      rw [h1, yCoord, yCoord, hx]
    | right a => exact absurd (hl _ List.mem_cons_self) (by simp)

/-- At fixed times the two parts of the form of an edge, with the factor of its derivatives, are the
heat kernel and the propagator with these derivatives. -/
theorem kernel_fixed (hE : E ⊆ G.edgeSet D) (w : JointSpace n Dᶜ.card h t r s) {τ : Times m}
    {e : Fin m} (hτ : 0 < τ e) :
    heatWordFactor (edgeWord u e) (τ e)
          (merge D h t r s w (G.src e) - merge D h t r s w (G.tgt e)) •
        heatPart D G E h t r s e (merge D h t r s w, τ) =
          edgeKernel D G E u (fun _ _ y => propagatorK (y,τ e)) e w ∧
      heatWordFactor (edgeWord u e) (τ e)
          (merge D h t r s w (G.src e) - merge D h t r s w (G.tgt e)) •
        propagatorPart D G E h t r s e (merge D h t r s w, τ) =
          edgeKernel D G E u (fun _ _ y => propagatorP (y,τ e)) e w := by
  have hq : 0 < (merge D h t r s w, τ).2 e := hτ
  by_cases he : e ∈ E
  · have ht : (tangentPoint (merge D h t r s w, τ)).1 = w.1 :=
      congrArg Prod.fst (tangent_ambient D (w,τ))
    rw [(parts_defect D G hq he).1, (parts_defect D G hq he).2, ht]
    simp only [edgeKernel, he, ite_true]
    split_ifs with hl
    · rw [word_tangent hl (τ e) (x := w.1 (G.src e) - w.1 (G.tgt e)) fun a => by rw [← ht]; rfl,
        G.jetPull_heatBase _ _ _ hτ, G.jetPull_heat _ _ _ hτ, ← G.parametrixPull_heatBase,
        ← G.parametrixPull_heat _ _ hτ, map_smul, map_smul]
      exact ⟨rfl, rfl⟩
    · push Not at hl
      obtain ⟨i, hi, hh⟩ := hl
      have h0 := shift_zero D G (hE he) (⟨i.val-h, by omega⟩ : Fin r) (w,τ)
      rw [G.lift_anchoredEdgeMap, show Fin.natAdd h (⟨i.val-h, by omega⟩ : Fin r) = i by
        ext; simp; omega] at h0
      rw [heatWordFactor, List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, neg_eq_zero.mpr h0⟩),
        zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
  · rw [(parts_bulk D G hq he).1, (parts_bulk D G hq he).2]
    simp only [edgeKernel, he, ite_false]
    rw [G.jetPull_heatBase _ _ _ hτ, G.jetPull_heat _ _ _ hτ, ← G.parametrixPull_heatBase,
      ← G.parametrixPull_heat _ _ hτ, map_smul, map_smul]
    exact ⟨rfl, rfl⟩

/-- The integral of the propagator at a fixed time is the propagator `P_ε^L`. -/
theorem kernel_slab {ε : ℝ} (hε : 0 < ε) (L : ℝ) (e : Fin m) (w : JointSpace n Dᶜ.card h t r s) :
    Grassmann.integral (volume.restrict (Icc ε L))
        (fun τ => edgeKernel D G E u (fun _ _ y => propagatorP (y,τ)) e w) =
          edgeKernel D G E u (fun _ _ => slabPropagator ε L) e w ∧
      ∀ I, IntegrableOn (fun τ => coeff I (edgeKernel D G E u (fun _ _ y => propagatorP (y,τ)) e w))
        (Icc ε L) := by
  have hF {H T : ℕ} (F : Grassmann (PosDir n H T) →ₐ[ℂ] Grassmann (Dir D m h t r s))
      (l : List (Fin H)) (y : Space H T) :=
    have hi (K) := G.jetPull_heat_time_integrable e l ε L hε K y
    And.intro ((integral_linear _ F.toLinearMap _ hi).trans
      (congrArg F (G.jetPull_slab_integral e l ε L hε y)))
      fun I => Grassmann.integrable_linear (coeff I ∘ₗ F.toLinearMap) hi
  unfold edgeKernel
  split_ifs
  · exact hF (tangentTest D m h t r s) _ _
  · simp [Grassmann.integral]
  · exact hF (pullForm D m h t r s) _ _

end Kernels

section Times

variable {n m k h t r s : ℕ} (D : Finset (Fin n))

/-- The integrand with the forms `S e` in the positions on the edges, in the order of the edges and
in front of the test form. -/
def positionProduct (a : TestForm n (h+r) (t+s)) (S : Fin m → Grassmann (Dir D m h t r s))
    (w : JointSpace n Dᶜ.card h t r s) : ℂ :=
  normalization D h r * coeff (output D h t r s ∅)
    ((List.ofFn S).prod * pullForm D m h t r s (a (merge D h t r s w)))

variable {D} {G : Graph n m} {E : Finset (Fin m)} {u : Fin k → Fin m × Fin (h+r)}
  (a : TestForm n (h+r) (t+s)) (w : JointSpace n Dᶜ.card h t r s)

/-- The factors of the holomorphic derivatives are distributed over the edges. -/
theorem wickDensity_kernels {f : Fin m → Form (X n m h t r s) (Dir D m h t r s)} {τ : Times m}
    {S : Fin m → Grassmann (Dir D m h t r s)} (hf : ∀ e, heatWordFactor (edgeWord u e) (τ e)
      (merge D h t r s w (G.src e) - merge D h t r s w (G.tgt e)) •
        f e (merge D h t r s w, τ) = S e) :
    wickDensity D G u a f (w,τ) = positionProduct D a S w := by
  have hp : (List.ofFn S).prod =
      G.lift.zFactor u (ambient D (w,τ)) • (List.ofFn fun e => f e (ambient D (w,τ))).prod := by
    rw [show G.lift.zFactor u (ambient D (w,τ)) = _ from G.zFactor_edgeWord u _ τ, ← funext hf,
      List.ofFn_eq_map, prod_map_smul', ← List.ofFn_eq_map, List.prod_ofFn, ← List.ofFn_eq_map]
    rfl
  rw [positionProduct, hp, wickDensity, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
  rfl

/-- The integral over the times acts on each edge separately. -/
theorem times_integral {ε : ℝ} (hε : 0 < ε) (L : ℝ) (hE : E ⊆ G.edgeSet D) :
    ∫ τ in Icc (fun _ => ε) (fun _ => L), wickDensity D G u a (propagatorPart D G E h t r s) (w,τ) =
      positionProduct D a (fun e => edgeKernel D G E u (fun _ _ => slabPropagator ε L) e w) w := by
  rw [setIntegral_congr_fun measurableSet_Icc fun (τ : Times m) (hτ : τ ∈ Icc _ _) =>
    wickDensity_kernels a w fun e => (kernel_fixed hE w (hε.trans_le (hτ.1 e))).2]
  have hp := ordered_product_integral (fun _ : Fin m => volume.restrict (Icc ε L))
    (fun e τ => edgeKernel D G E u (fun _ _ y => propagatorP (y,τ)) e w)
    (fun e => (kernel_slab hε L e w).2) (coeff (output D h t r s ∅) ∘ₗ
      LinearMap.mulRight ℂ (pullForm D m h t r s (a (merge D h t r s w)))) 1
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul,
    fun e => (kernel_slab (D := D) (G := G) (E := E) (u := u) hε L e w).1] at hp
  simp only [positionProduct]
  rw [integral_const_mul, ← pi_univ_Icc, show (volume : Measure (Fin m → ℝ)) =
    Measure.pi fun _ => volume from rfl, Measure.restrict_pi_pi, hp]

end Times

section Exchange

variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n (m+1)) (E : Finset (Fin (m+1)))
  (u : Fin k → Fin (m+1) × Fin (h+r))

/-- The heat kernel `K_L` on the edge `e` and the propagators `P_ε^L` on the other edges. -/
def faceKernel (ε L : ℝ) (e j : Fin (m+1)) (w : JointSpace n Dᶜ.card h t r s) :
    Grassmann (Dir D (m+1) h t r s) :=
  if j = e then edgeKernel D G E u (fun _ _ y => propagatorK (y,L)) j w
  else edgeKernel D G E u (fun _ _ => slabPropagator ε L) j w

variable {D G E u} {a : TestForm n (h+r) (t+s)} {ε L : ℝ} (hε : 0 < ε)

include hε in
/-- The integral over the times of the other edges, on the face `t_e = L`. -/
theorem face_integral (hL : 0 < L) (hE : E ⊆ G.edgeSet D) (w : JointSpace n Dᶜ.card h t r s)
    (e : Fin (m+1)) :
    ∫ x in timeBox m ε L, wickDensity D G u a (facePart D G E h t r s e)
        (w, Fin.insertNth (α := fun _ => ℝ) e L x) =
      positionProduct D a (fun j => faceKernel D G E u ε L e j w) w := by
  let v (j : Fin (m+1)) (τ : ℝ) := if j = e then
      edgeKernel D G E u (fun _ _ y => propagatorK (y,τ)) j w
    else edgeKernel D G E u (fun _ _ y => propagatorP (y,τ)) j w
  rw [timeBox, setIntegral_congr_fun measurableSet_Icc fun x hx => wickDensity_kernels a w
    (S := fun j => v j (Fin.insertNth (α := fun _ => ℝ) e L x j)) fun j => by
      have ht := kernel_fixed (u := u) hE w
        (insertNth_pos e hL (fun i => hε.trans_le (hx.1 i)) j)
      unfold facePart
      simp only [v]
      split_ifs
      exacts [ht.1, ht.2]]
  have hv (i : Fin m) : v (e.succAbove i) = fun τ =>
      edgeKernel D G E u (fun _ _ y => propagatorP (y,τ)) (e.succAbove i) w :=
    funext fun τ => ite_eq_right (e.succAbove_ne i)
  have hp := ordered_mark_product_integral (fun _ : Fin m => volume.restrict (Icc ε L))
    (coeff (output D h t r s ∅) ∘ₗ LinearMap.mulRight ℂ
      (pullForm D (m+1) h t r s (a (merge D h t r s w)))) 1 e L v
    (fun i => by rw [hv]; exact (kernel_slab hε L _ w).2)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul, hv,
    fun e => (kernel_slab (D := D) (G := G) (E := E) (u := u) hε L e w).1] at hp
  simp only [positionProduct]
  rw [integral_const_mul, ← pi_univ_Icc, show (volume : Measure (Fin m → ℝ)) =
    Measure.pi fun _ => volume from rfl, Measure.restrict_pi_pi, hp]
  congr 5
  funext j
  refine Fin.succAboveCases e ?_ (fun i => ?_) j
  · simp [faceKernel, v]
  · rw [Fin.insertNth_apply_succAbove, faceKernel, ite_eq_right (e.succAbove_ne i)]

attribute [local instance] jointBorel jointHaar

local instance jointFinite {p : ℕ} : SFinite (volume : Measure (JointSpace n p h t r s)) :=
  Measure.prod.instSFinite (μ := (volume : Measure (Positions n h t)))
    (ν := (volume : Measure (Positions p r s)))

/-- Absolute convergence jointly in the positions and in a compact set of positive times. -/
theorem density_integrable (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (ha : IsTestData a)
    (K : Finset (Fin (m+1))) {N : ℕ} {B : Set (Times N)} (hB : IsCompact B)
    {ψ : Times N → Times (m+1)} (hψ : Continuous ψ) (hp : MapsTo ψ B (posTimes (m+1))) :
    Integrable (fun p : JointSpace n Dᶜ.card h t r s × Times N =>
      density D G E h t r s u a K (p.1, ψ p.2)) (volume.prod (volume.restrict B)) := by
  have hi := (((gauss G E u a hg ha (coeff (output D h t r s K) ∘ₗ
    (ExteriorAlgebra.map (proj D (m+1) h t r s)).toLinearMap)).restrict_fibre (merge D h t r s)
      (merge_norm D)).integrable_product_param ψ hψ hB hp
        (volume : Measure (JointSpace n Dᶜ.card h t r s)) volume).const_mul (normalization D h r)
  refine hi.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hB.measurableSet)]
    with p hx
  have hs := projected D G E u a hE (p.1, ψ p.2) (hp hx)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [show ((merge D h t r s) p.1, ψ p.2) = ambient D (p.1, ψ p.2) from rfl, hs, map_smul,
    smul_eq_mul, density, mul_assoc]

/-- The integral over the positions may be taken last, and it converges absolutely. -/
theorem positions_last (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (ha : IsTestData a)
    (K : Finset (Fin (m+1))) {N : ℕ} {B : Set (Times N)} (hB : IsCompact B)
    {ψ : Times N → Times (m+1)} (hψ : Continuous ψ) (hp : MapsTo ψ B (posTimes (m+1)))
    {f : JointSpace n Dᶜ.card h t r s × Times (m+1) → ℂ} (c : ℂ)
    (hf : ∀ z, z.2 ∈ posTimes (m+1) → c * density D G E h t r s u a K z = f z) :
    Integrable (fun w => ∫ x in B, f (w, ψ x)) ∧
      ∫ x in B, integratePos f (ψ x) = ∫ w, ∫ x in B, f (w, ψ x) := by
  have hi : Integrable (Function.uncurry fun w x => f (w, ψ x))
      (volume.prod (volume.restrict B)) := by
    refine ((density_integrable (u := u) hg hE ha K hB hψ hp).const_mul c).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hB.measurableSet)]
      with p hx
    exact hf _ (hp hx)
  exact ⟨hi.integral_prod_left, (integral_integral_swap hi).symm⟩

include hε in
/-- The amplitude without its sign, for any test form. The integral over the positions converges
absolutely. -/
theorem regulated_slab (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (ha : IsTestData a) (L : ℝ) :
    let F := fun w => positionProduct D a
      (fun e => edgeKernel D G E u (fun _ _ => slabPropagator ε L) e w) w
    Integrable F ∧
      regulated (wickDensity D G u a (propagatorPart D G E h t r s)) L ε = ∫ w, F w := by
  have hs := positions_last (ψ := id) (B := Icc (fun _ => ε) fun _ => L) hg hE ha Finset.univ
    isCompact_Icc continuous_id (fun τ hτ j => hε.trans_le (hτ.1 j)) _ fun z hz =>
      mixedOrder_density D G E u a hz
  simpa only [id_eq, regulated, times_integral a _ hε L hE] using hs

end Exchange

namespace Diagram

variable {h t r s : ℕ} (d : Diagram h t r s) {ε L : ℝ} (hε : 0 < ε)

include hε

/-- An upper face without its sign. The integral over the positions converges absolutely. -/
theorem face_slab (hL : 0 < L) (e : Fin (d.m+1)) :
    let F := fun w => positionProduct d.D d.a (fun j => faceKernel d.D d.G d.E d.q ε L e j w) w
    Integrable F ∧ ∫ x in timeBox d.m ε L, integratePos (wickDensity d.D d.G d.q d.a
      (facePart d.D d.G d.E h t r s e)) (Fin.insertNth (α := fun _ => ℝ) e L x) = ∫ w, F w := by
  let i := ∑ j ∈ Finset.Iio e, (edgeDegree d.E h t r s j - 1)
  have hs := positions_last (u := d.q) (f := wickDensity d.D d.G d.q d.a
    (facePart d.D d.G d.E h t r s e)) (B := timeBox d.m ε L) d.connected d.allowed d.test
      (Finset.univ.erase e) isCompact_Icc (continuous_const.finInsertNth e continuous_id)
        (fun x hx => insertNth_pos e hL fun j => hε.trans_le (hx.1 j))
          ((-1) ^ d.positionDegree * (-1) ^ i * (mixedMaster d.D d.E h t r s * d.faceSign e))
            fun z hz => by
    have h1 (j : ℕ) : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-1) ^ d.positionDegree * (-1) ^ i * d.mixedMaster_face e hz +
      wickDensity d.D d.G d.q d.a (facePart d.D d.G d.E h t r s e) z *
        ((-1) ^ i * (-1) ^ i * h1 d.positionDegree + h1 i)
  simpa only [id_eq, face_integral hε hL d.allowed _ e] using hs

/-- **The amplitude in Wick's order.** With the sign `mixedOrder` the regulated amplitude is the
integral over the positions of the propagators `P_ε^L` of the edges, in their order and with their
holomorphic derivatives, times the test form. -/
theorem mixedOrder_integral : mixedOrder d.D d.E h t r s * regulated d.density L ε =
    ∫ w, positionProduct d.D d.a
      (fun e => edgeKernel d.D d.G d.E d.q (fun _ _ => slabPropagator ε L) e w) w := by
  rw [d.mixedOrder_regulated hε L, (regulated_slab hε d.connected d.allowed d.test L).2]

/-- **The anomaly in Wick's order.** With the sign `mixedMaster` it is the integral over the
positions with the heat kernel `K_L` on one of the edges, summed over the edges, plus the term with
the differentiated test form. The sign in front moves the integrals past the odd parameter. -/
theorem mixedMaster_integral (hL : 0 < L) :
    mixedMaster d.D d.E h t r s * d.anomalyAt ε L = (-1) ^ d.positionDegree *
      (∑ e, (-1) ^ (∑ j ∈ Finset.Iio e, (edgeDegree d.E h t r s j - 1)) *
          (∫ w, positionProduct d.D d.a (fun j => faceKernel d.D d.G d.E d.q ε L e j w) w) +
        (-1) ^ (∑ j, (edgeDegree d.E h t r s j - 1)) *
          ∫ w, positionProduct d.D (Form.d (posFrame _ _ _) d.a)
            (fun e => edgeKernel d.D d.G d.E d.q (fun _ _ => slabPropagator ε L) e w) w) := by
  rw [d.mixedMaster_anomalyAt hε hL, (regulated_slab hε d.connected d.allowed d.test.d L).2]
  simp only [(d.face_slab hε hL _).2]

end Diagram

end HTProof.Graph.Defect.Intrinsic
end

module

public import HTProof.Universal.Wall.LeafEdge
public import HTProof.Universal.Wall.LeafPositions
public import HTProof.Universal.Wall.WickValues
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A leaf, integrated over the wall

Layer U, for statement D13 of `SPEC.md`. In the order of Wick's theorem the integrand of the graph
with a leaf at the vertex `v` is a function of the position `y` of the new vertex relative to `v`
and of the time `τ` of the new edge, times the integrand of the old graph (`wickDensity_leaf`). The
first factor is `leafKernel`, the heat kernel of the wall at the time `τ` with the holomorphic
derivatives of the new edge. Its integral over the wall is one, and it is zero if there are
derivatives (`integral_leafKernel`).

So the integral over the positions for the graph with the leaf is an integral for the old graph. If
the new edge carries the propagator, there is the factor `-(-1)^(h+t) lineKernel u τ` under the
integral, where `u` is the height of `v` (`integral_leaf`). If it carries the heat kernel, the test
form of the old graph gets the one-form `jumpSlope τ u du` in front (`integral_leaf_heat`). No
convergence is needed for these formulas, because the variables separate.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic.WallLeaf
open Grassmann GraphDir MeasureTheory
open scoped Classical

/-! ### The heat kernel of the wall -/

section Kernel

variable {h t : ℕ}

/-- The heat kernel of the wall with derivatives, normalized for the integral over the wall. -/
def leafKernel (l : List (Fin h)) (τ : ℝ) (y : Space h t) : ℂ :=
  ((Real.pi ^ (-(h : ℝ)) : ℝ) : ℂ) * (heatWordFactor l τ y * HTProof.heatDensity τ y)

/-- The rotation of all complex coordinates by a phase. -/
def turn (c : Circle) (x : Space h t) : Space h t := (fun a => (c : ℂ) * x.1 a, x.2)

theorem turn_turn {c d : Circle} (hc : c * d = 1) (x : Space h t) : turn c (turn d x) = x := by
  have h1 : (c : ℂ) * (d : ℂ) = 1 := by rw [← Circle.coe_mul, hc, Circle.coe_one]
  exact Prod.ext (funext fun a => by simp only [turn]; rw [← mul_assoc, h1, one_mul]) rfl

theorem turn_preserving (c : Circle) : MeasurePreserving (turn c : Space h t → Space h t) :=
  (volume_preserving_pi (f := fun _ : Fin h => fun z : ℂ => (c : ℂ) * z) fun _ =>
    (rotation c).measurePreserving).prod (MeasurePreserving.id volume)

theorem leafKernel_turn (c : Circle) (l : List (Fin h)) {τ : ℝ} (hτ : 0 < τ) (x : Space h t) :
    leafKernel l τ (turn c x) = ((starRingEnd ℂ) c) ^ l.length * leafKernel l τ x := by
  have h1 : heatWordFactor l τ (turn c x) =
      ((starRingEnd ℂ) c) ^ l.length * heatWordFactor l τ x := by
    induction l with
    | nil => simp [heatWordFactor]
    | cons a l ih =>
      simp only [heatWordFactor, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
      rw [ih, pow_succ]
      simp only [yCoord, turn, map_mul]
      ring
  have h2 : HTProof.heatDensity τ (turn c x) = HTProof.heatDensity τ x := by
    rw [heatDensity_eq_ofReal hτ, heatDensity_eq_ofReal hτ]
    simp [heatRho, turn]
  rw [leafKernel, leafKernel, h1, h2]
  ring

/-- **The heat kernel of the wall, integrated over the wall**, is one. With holomorphic derivatives
it is zero, by the rotations of the complex coordinates. -/
theorem integral_leafKernel (l : List (Fin h)) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y : Space h t, leafKernel l τ y = if l = [] then 1 else 0 := by
  split_ifs with hl
  · subst hl
    have h1 := heatIntegral_one (H := h) (T := t) hτ
    rw [heatIntegral, ← integral_const_mul] at h1
    exact h1
  · -- a rotation which multiplies the integral by `-1`
    have h0 : (l.length : ℂ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hl).ne'
    let c : Circle := Circle.exp (Real.pi / l.length)
    have hc : ((starRingEnd ℂ) (c : ℂ)) ^ l.length = -1 := by
      rw [← map_pow, Circle.coe_exp, ← Complex.exp_nat_mul,
        show (l.length : ℂ) * (((Real.pi / l.length : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
          push_cast
          field_simp, Complex.exp_pi_mul_I]
      simp
    let e : Space h t ≃ᵐ Space h t :=
      ⟨⟨turn c, turn c⁻¹, turn_turn (inv_mul_cancel c), turn_turn (mul_inv_cancel c)⟩,
        (turn_preserving c).measurable, (turn_preserving c⁻¹).measurable⟩
    have h1 : ∫ x, leafKernel l τ (turn c x) = ∫ x : Space h t, leafKernel l τ x :=
      (turn_preserving c : MeasurePreserving e).integral_comp' (leafKernel l τ)
    simp only [leafKernel_turn c l hτ, hc, neg_one_mul, integral_neg] at h1
    exact self_eq_neg.mp h1.symm

end Kernel

/-! ### The integrand of a graph with a leaf -/

variable {n m k h t : ℕ} (D : Finset (Fin n)) (G : Graph n m) (v : Fin n)
  (u : Fin k → Fin m × Fin (h+0)) (l : List (Fin (h+0)))

/-- The factor of the derivatives on the new edge. -/
theorem zFactor_leaf (q : X (n+1) (m+1) h t 0 1) :
    (G.withLeaf v).lift.zFactor (leafWords l u) q =
      heatWordFactor (H := h) l (q.2 0) (wallPart v q) *
        G.lift.zFactor u (forget n m h t 0 1 q) := by
  simp only [zFactor, lift_anchoredEdgeMap]
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [heatWordFactor, ← List.prod_ofFn]
    conv_rhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    simp only [leafWords, Fin.append_left]
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [leafWords, Fin.append_right]
    rfl

/-- The normalization of the integral over the positions, with one more vertex on the wall. -/
theorem normalization_leaf : normalization (leafMarks D) h 0 =
    ((Real.pi ^ (-(h : ℝ)) : ℝ) : ℂ) * normalization D h 0 := by
  rw [normalization, normalization, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
  congr 2
  push_cast
  ring

/-- The height of the vertex `v`. -/
def heightAt (v : Fin n) (z : JointSpace n Dᶜ.card h t 0 1) : ℝ :=
  height (merge D h t 0 1 z v)

variable {D G v u l} {E : Finset (Fin m)} {b : TestForm n (h+0) (t+1)}
  {f : Fin m → Form (X n m h t 0 1) (Dir D m h t 0 1)}
  {f' : Fin (m+1) → Form (X (n+1) (m+1) h t 0 1) (Dir (leafMarks D) (m+1) h t 0 1)}
  {τ : Times (m+1)}

/-- **The integrand of a graph with a leaf.** Let the old edges carry the same forms `f` as in the
old graph. Let the form on the new edge, in front of a form `B` of the old graph, give the heat
kernel of the wall, times a number `c`, times the coefficient of the form `F B` of the old graph. -/
theorem wickDensity_leaf {z : JointSpace (n+1) (leafMarks D)ᶜ.card h t 0 1}
    (hf : ∀ e, f' e.succ (ambient (leafMarks D) (z, τ)) = Grassmann.ext (oldDir D m h t 0 1)
      (f e (ambient D ((splitLeaf D h t 0 1 z).2, fun e => τ e.succ)))) {c : ℂ}
    {F : Grassmann (Dir D m h t 0 1) → Grassmann (Dir D m h t 0 1)}
    (h0 : ∀ B, coeff (output (leafMarks D) h t 0 1 ∅)
        (f' 0 (ambient (leafMarks D) (z, τ)) * Grassmann.ext (oldDir D m h t 0 1) B) =
      HTProof.heatDensity (τ 0) (wallPart v (ambient (leafMarks D) (z, τ))) * c *
        coeff (output D h t 0 1 ∅) (F B)) :
    wickDensity (leafMarks D) (G.withLeaf v) (leafWords l u) (leafForm b) f' (z, τ) =
      leafKernel (h := h) l (τ 0) (shiftLeaf D v h t 0 1 z).1 * (c * (normalization D h 0 *
        G.lift.zFactor u (ambient D ((shiftLeaf D v h t 0 1 z).2, fun e => τ e.succ)) *
          coeff (output D h t 0 1 ∅) (F ((List.ofFn fun e => f e
            (ambient D ((shiftLeaf D v h t 0 1 z).2, fun e => τ e.succ))).prod *
              pullForm D m h t 0 1
                (b (ambient D ((shiftLeaf D v h t 0 1 z).2, fun e => τ e.succ)).1))))) := by
  have h1 : leafForm b (ambient (leafMarks D) (z, τ)).1 = Grassmann.ext leafDir
      (b (ambient D ((splitLeaf D h t 0 1 z).2, fun e => τ e.succ)).1) := by
    rw [← forget_ambient]
    rfl
  have h2 : wallPart v (ambient (leafMarks D) (z, τ)) = (shiftLeaf D v h t 0 1 z).1 := by
    rw [wallPart, tangent_leaf, shiftLeaf_apply]
  rw [wickDensity, zFactor_leaf, normalization_leaf, h1, pullForm_old, List.ofFn_succ,
    List.prod_cons, mul_assoc (f' 0 _), show (List.ofFn fun e => f' e.succ _).prod =
      Grassmann.ext (oldDir D m h t 0 1) (List.ofFn fun e => f e
        (ambient D ((splitLeaf D h t 0 1 z).2, fun e => τ e.succ))).prod by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (fun f => (List.ofFn f).prod) (funext hf), ← map_mul, h0, forget_ambient,
    show (ambient (leafMarks D) (z, τ)).2 0 = τ 0 from rfl, h2, leafKernel]
  simp only [shiftLeaf_apply]
  ring

theorem height_leaf (z : JointSpace (n+1) (leafMarks D)ᶜ.card h t 0 1) :
    ((ambient (leafMarks D) (z, τ)).1 v.succ).2 (Fin.last t) =
      heightAt D v (shiftLeaf D v h t 0 1 z).2 :=
  congrArg (fun x : Space (h+0) (t+1) => x.2 (Fin.last t)) (merge_leaf D z v)

/-! ### The integral over the positions -/

/-- The integral of a function of the relative position of the new vertex times a function of the
positions of the old vertices. -/
theorem integral_shiftLeaf (h0 : 0 < τ 0) (g : JointSpace n Dᶜ.card h t 0 1 → ℂ)
    {F : JointSpace (n+1) (leafMarks D)ᶜ.card h t 0 1 → ℂ}
    (hF : ∀ z, F z = leafKernel (h := h) l (τ 0) (shiftLeaf D v h t 0 1 z).1 *
      g (shiftLeaf D v h t 0 1 z).2) :
    ∫ z, F z = (if l = [] then 1 else 0) * ∫ z, g z := by
  have : SFinite (volume : Measure (JointSpace n Dᶜ.card h t 0 1)) := Measure.prod.instSFinite
  rw [funext hF, (shiftLeaf_preserving D v).integral_comp'
    (fun p : Space h t × JointSpace n Dᶜ.card h t 0 1 => leafKernel (h := h) l (τ 0) p.1 * g p.2),
    Measure.volume_eq_prod, integral_prod_mul (leafKernel (h := h) l (τ 0)) g,
    integral_leafKernel _ h0]

variable (hf : ∀ e z, f' e.succ (ambient (leafMarks D) (z, τ)) =
  Grassmann.ext (oldDir D m h t 0 1)
    (f e (ambient D ((splitLeaf D h t 0 1 z).2, fun e => τ e.succ))))

include hf

/-- **The integral over the positions for a graph with a leaf**, at fixed times. -/
theorem integral_leaf (h0 : 0 < τ 0)
    (hf0 : f' 0 = propagatorPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0) :
    ∫ z, wickDensity (leafMarks D) (G.withLeaf v) (leafWords l u) (leafForm b) f' (z, τ) =
      (if l = [] then 1 else 0) * ((-1 : ℂ) ^ (h+t) *
        ∫ z : JointSpace n Dᶜ.card h t 0 1, ((-lineKernel (heightAt D v z) (τ 0) : ℝ) : ℂ) *
          wickDensity D G u b f (z, fun e => τ e.succ)) := by
  rw [← integral_const_mul]
  refine integral_shiftLeaf h0 _ fun z => (wickDensity_leaf (hf · z) (F := id)
    (c := (-1) ^ (h+t) * ((-lineKernel (heightAt D v (shiftLeaf D v h t 0 1 z).2) (τ 0) : ℝ) : ℂ))
      fun B => ?_).trans (congrArg _ (mul_assoc _ _ _))
  rw [hf0, coeff_propagator D G v E (on_ambient (leafMarks D) (z, τ)) h0, height_leaf,
    show (ambient (leafMarks D) (z, τ)).2 0 = τ 0 from rfl, id_eq]
  ring

/-- **The integral over the positions for a graph with a leaf**, if the new edge carries the heat
kernel. The numbers `r e` are the degrees of the forms on the other edges. -/
theorem integral_leaf_heat (h0 : 0 < τ 0)
    (hf0 : f' 0 = heatPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0) {r : Fin m → ℕ}
    (hr : ∀ e z, HasParity (r e) (f e (ambient D (z, fun e => τ e.succ)))) :
    ∫ z, wickDensity (leafMarks D) (G.withLeaf v) (leafWords l u) (leafForm b) f' (z, τ) =
      (if l = [] then 1 else 0) * ((-1 : ℂ) ^ (∑ e, r e) *
        ∫ z : JointSpace n Dᶜ.card h t 0 1, wickDensity D G u (slopeAt (τ 0) v b) f
          (z, fun e => τ e.succ)) := by
  rw [← integral_const_mul]
  refine integral_shiftLeaf h0 _ fun z => (wickDensity_leaf (hf · z)
    (c := (jumpSlope (τ 0) (heightAt D v (shiftLeaf D v h t 0 1 z).2) : ℂ))
      (F := (pullForm D m h t 0 1 (θ (heightDir h t v)) * ·)) fun B => ?_).trans
        (congrArg (leafKernel (h := h) l _ _ * ·) ?_)
  · rw [hf0, coeff_heat D G v E (on_ambient (leafMarks D) (z, τ)) h0, height_leaf]
    rfl
  -- the one-form passes the forms of the old edges
  have h1 : HasParity 1 (pullForm D m h t 0 1 (θ (heightDir h t v))) := by
    rw [pullForm, AlgHom.comp_apply, posEmbed_θ, θ, ExteriorAlgebra.map_apply_ι, HasParity,
      dilate_ι, pow_one]
  rw [← mul_assoc (pullForm D m h t 0 1 _), h1.comm (HasParity.prod (hr · _)), one_mul,
    smul_mul_assoc, map_smul, smul_eq_mul, wickDensity]
  simp only [slopeAt, map_smul, map_mul, mul_smul_comm, smul_eq_mul, mul_assoc]
  rw [show height ((ambient D ((shiftLeaf D v h t 0 1 z).2, fun e => τ e.succ)).1 v) =
    heightAt D v (shiftLeaf D v h t 0 1 z).2 from rfl]
  ring

end HTProof.Graph.Defect.Intrinsic.WallLeaf
end

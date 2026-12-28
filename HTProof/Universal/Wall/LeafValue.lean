module

public import HTProof.Universal.Wall.LeafIntegral

/-!
# A leaf, integrated over the wall and over the time of its edge

Layer U, for statement D13 of `SPEC.md`. A graph `G`, with any number of vertices on the wall and
of edges, gets a leaf at the vertex `v`. The times of the edges of `G` are fixed, and the time `a`
of the new edge is integrated up to `L`. The result is the integral over the positions for `G` with
one more factor in the test form, the function `jump L u = ½ sign u - ½ erf(u/√L)` of the height `u`
of `v`, times the sign `(-1)^(h+t)`. This holds for the value (`fixedValue_leaf`) and for the upper
faces of the edges of `G` (`fixedFace_leaf`). On the upper face of the new edge the leaf gives the
one-form `jumpSlope L u du` (`fixedFace_new`). With holomorphic derivatives on the new edge
everything vanishes.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory WallLeaf
open scoped Classical

variable {n m k h t : ℕ} {D : Finset (Fin n)}

/-- **A leaf, integrated over the wall and over the time of its edge**, at fixed times `τ` of the
other edges. These edges carry any forms `f`. -/
theorem integral_leaf_time {G : Graph n m} {v : Fin n} {u : Fin k → Fin m × Fin (h+0)}
    {l : List (Fin (h+0))} {E : Finset (Fin m)} {b : TestForm n (h+0) (t+1)}
    {f : Fin m → Form (X n m h t 0 1) (Dir D m h t 0 1)}
    {f' : Fin (m+1) → Form (X (n+1) (m+1) h t 0 1) (Dir (leafMarks D) (m+1) h t 0 1)}
    (hf : ∀ e q, 0 < q.2 e.succ → f' e.succ q = Grassmann.ext (oldDir D m h t 0 1)
      (f e (forget n m h t 0 1 q)))
    (hf0 : f' 0 = propagatorPart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0)
    {L : ℝ} (hL : 0 < L) {τ : Times m} (hτ : ∀ e, 0 < τ e)
    (hi : Integrable fun z : JointSpace n Dᶜ.card h t 0 1 => wickDensity D G u b f (z, τ)) :
    ∫ a in Set.Ioc 0 L, ∫ z, wickDensity (leafMarks D) (G.withLeaf v) (leafWords l u) (leafForm b)
        f' (z, (Fin.cons a τ : Times (m+1))) =
      (if l = [] then 1 else 0) * (leafSign h t *
        ∫ z : JointSpace n Dᶜ.card h t 0 1, wickDensity D G u (jumpAt L v b) f (z, τ)) := by
  have : SFinite (volume : Measure (JointSpace n Dᶜ.card h t 0 1)) := Measure.prod.instSFinite
  have h1 : Measurable (heightAt D v (h := h) (t := t)) :=
    (show Measurable fun x : Positions n (h+0) (t+1) => (x v).2 (Fin.last t) by fun_prop).comp
      (merge D h t 0 1).continuous.measurable
  have h2 (a : ℝ) (ha : a ∈ Set.Ioc 0 L) := integral_leaf (D := D) (G := G) (v := v) (u := u)
    (l := l) (E := E) (b := b) (f := f) (f' := f') (τ := (Fin.cons a τ : Times (m+1)))
    (fun e z => by
      have h3 := hf e (ambient (leafMarks D) (z, (Fin.cons a τ : Times (m+1)))) (hτ e)
      rwa [forget_ambient] at h3) ha.1 hf0
  rw [setIntegral_congr_fun measurableSet_Ioc h2, integral_const_mul, integral_const_mul]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [integral_mul_jump hi h1 hL]
  refine congrArg (fun x => _ * (_ * x)) (integral_congr_ae (.of_forall fun z => ?_))
  simp only [wickDensity, jumpAt, map_smul, mul_smul_comm, smul_eq_mul]
  exact mul_left_comm _ _ _

variable {E : Finset (Fin m)} {v : Fin n} {l : List (Fin (h+0))} {b : TestForm n (h+0) (t+1)}
  {L : ℝ} (hL : 0 < L)

include hL

/-- **The value of a graph with a leaf**, integrated over the time of the new edge. -/
theorem fixedValue_leaf {G : Graph n m} {u : Fin k → Fin m × Fin (h+0)} {x : Times m}
    (hx : x ∈ cube m L)
    (hi : Integrable fun z => wickDensity D G u b (propagatorPart D G E h t 0 1) (z, x)) :
    ∫ a in Set.Ioc 0 L, fixedValue (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
        (leafForm b) (Fin.cons a x) =
      (if l = [] then 1 else 0) * (leafSign h t * fixedValue D G E u (jumpAt L v b) x) :=
  integral_leaf_time (fun e _ hq => propagatorPart_old D G v E e hq) rfl hL (cube_pos hx) hi

/-- **The upper face of the new edge.** -/
theorem fixedFace_new {G : Graph n m} {u : Fin k → Fin m × Fin (h+0)} {x : Times m}
    (hx : x ∈ cube m L) :
    fixedFace (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u) (leafForm b) 0 L x =
      (if l = [] then 1 else 0) * ((-1 : ℂ) ^ (∑ e, reduced (edgeDegree E h t 0 1) e) *
        fixedValue D G E u (slopeAt L v b) x) := by
  have h1 : (Fin.insertNth (α := fun _ => ℝ) 0 L x : Times (m+1)) = Fin.cons L x :=
    Fin.insertNth_zero' _ _
  rw [fixedFace, h1]
  refine integral_leaf_heat (f := propagatorPart D G E h t 0 1)
    (f' := facePart (leafMarks D) (G.withLeaf v) (leafEdges E) h t 0 1 0)
    (τ := (Fin.cons L x : Times (m+1))) (fun e z => ?_) hL (by rw [facePart, ite_eq_left rfl])
    (fun e z => (parts_parity D G (E := E) (cube_pos hx e)).2)
  rw [facePart, ite_eq_right (Fin.succ_ne_zero e), propagatorPart_old D G v E e (cube_pos hx e),
    forget_ambient]

/-- **The upper face of an old edge** for a graph with a leaf, integrated over the time of the new
edge. -/
theorem fixedFace_leaf {G : Graph n (m+1)} {E : Finset (Fin (m+1))}
    {u : Fin k → Fin (m+1) × Fin (h+0)} {e : Fin (m+1)} {x : Times m} (hx : x ∈ cube m L)
    (hi : Integrable fun z => wickDensity D G u b (facePart D G E h t 0 1 e)
      (z, Fin.insertNth (α := fun _ => ℝ) e L x)) :
    ∫ a in Set.Ioc 0 L, fixedFace (leafMarks D) (G.withLeaf v) (leafEdges E) (leafWords l u)
        (leafForm b) e.succ L (Fin.cons a x) =
      (if l = [] then 1 else 0) * (leafSign h t * fixedFace D G E u (jumpAt L v b) e L x) := by
  have h1 (a : ℝ) : (Fin.insertNth (α := fun _ => ℝ) e.succ L (Fin.cons a x) : Times (m+2)) =
      Fin.cons a (Fin.insertNth (α := fun _ => ℝ) e L x) := by
    rw [Fin.insertNth_eq_iff]
    refine ⟨by simp, funext fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.removeNth]
  simp only [fixedFace, h1]
  refine integral_leaf_time (E := E) (f := facePart D G E h t 0 1 e) (fun j q hq => ?_) ?_ hL
    (insertNth_pos e hL (cube_pos hx)) hi
  · unfold facePart
    by_cases hj : j = e
    · rw [ite_eq_left (congrArg Fin.succ hj), ite_eq_left hj]
      exact heatPart_old D G v E j hq
    · rw [ite_eq_right fun h => hj (Fin.succ_injective _ h), ite_eq_right hj]
      exact propagatorPart_old D G v E j hq
  · rw [facePart, ite_eq_right (Fin.succ_ne_zero e).symm]

end HTProof.Graph.Defect.Intrinsic
end

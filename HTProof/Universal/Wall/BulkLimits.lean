module

public import HTProof.Universal.UpperFaces
public import HTProof.Universal.Wall.FormValues
public import HTProof.Universal.Wall.WeightForms
public import HTProof.Universal.Wall.WickRegular
public import HTProof.Universal.HeatFaceIntegrand

/-!
# Limits of the smooth test forms, for graphs with bulk vertices only

Layer U, for statement D13 of `SPEC.md`. For a graph whose vertices are all in the bulk `ℂ^H × ℝ^T`,
the value and the anomaly are continuous functions of the test form: if functions `f k` converge to
`g` in the sense of `LocalLimit`, then the values and the anomalies for the test forms `f k` times
`a` tend to those for `g` times `a` (`TestIntegral.formValue_limit`,
`TestIntegral.formAnomaly_limit`). For statement D13 this is used for the graphs which have all
their vertices on the wall, so that `ℂ^H × ℝ^T` is the wall.

The value and the upper faces are integrals which are linear in the test form, with the kernels
`topKernel`, `sideKernel` and, for a graph with a single vertex, `vertexKernel`. These kernels are
regular by the estimates `Decay.bound` and `Decay.upper_bound` of the library, so that the
continuity is `Regular.limit`.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology Graph Grassmann
open Graph.Defect (cube cube_pos integral_cube_none)
open scoped Classical

variable {n m l H T : ℕ}

/-- All vertices are in the bulk, and their positions are the variables of integration. -/
abbrev allPositions (n H T : ℕ) : (Fin n → Space H T) →L[ℝ] (Fin n → Space H T) :=
  ContinuousLinearMap.id ℝ _

namespace Graph
section Edges
variable (G : Graph n (m+1)) (q : Fin l → Fin (m+1) × Fin H) (L : ℝ)

/-- The integrand of the value of the graph, as a linear function of the test form. -/
def topKernel (u : Fin (m+1) → ℝ) (x : Fin n → Space H T) : Grassmann (PosDir n H T) →ₗ[ℂ] ℂ :=
  G.lift.zFactor q (x, u) • G.heatEval x u

/-- The integrand of the upper face of the edge `e`. -/
def sideKernel (e : Fin (m+1)) (u : Fin m → ℝ) (x : Fin n → Space H T) :
    Grassmann (PosDir n H T) →ₗ[ℂ] ℂ :=
  G.lift.zFactor q (x, Fin.insertNth (α := fun _ => ℝ) e L u) •
    G.markedHeatEval x (Fin.insertNth (α := fun _ => ℝ) e L u) e

theorem positionIntegral_top (b : TestForm n H T) :
    positionIntegral (allPositions n H T) (G.topKernel q) b =
      fun u => coeff Finset.univ (G.wD b q u) := funext fun u => (G.heatTop_eq b q u).symm

theorem positionIntegral_side (e : Fin (m+1)) (b : TestForm n H T) :
    positionIntegral (allPositions n H T) (G.sideKernel q L e) b = fun u =>
      coeff Finset.univ (θ e * G.wD b q (Fin.insertNth (α := fun _ => ℝ) e L u)) :=
  funext fun _ => (G.markedHeatPosition_coefficient b q e _).symm

variable {L} (hG : G.Connected) (hd : 0 < H+T) (hL : 0 < L)
include hG hd hL

theorem regular_top : Regular L (allPositions n H T) (G.topKernel q) := by
  obtain ⟨s, hs, hm⟩ := Defect.Intrinsic.heatMajorant_eq (m+1)
  refine .of_eq hs (r := .id ℝ _) (fun _ => rfl) fun ha => ⟨1, _, fun u hu =>
    ⟨(hG.decay ha).position q (cube_pos hu), (one_mul _).symm⟩, ?_⟩
  rw [positionIntegral_top]
  simp only [← hm]
  exact ⟨(hG.decay ha).times q hd hL, (hG.decay ha).bound q hd hL⟩

theorem regular_side (e : Fin (m+1)) : Regular L (allPositions n H T) (G.sideKernel q L e) := by
  obtain ⟨s, hs, hm⟩ := Defect.Intrinsic.heatMajorant_eq m
  refine .of_eq hs (r := .id ℝ _) (fun _ => rfl) fun ha => ⟨1, _, fun u hu =>
    ⟨Decay.markedHeatPosition_integrable G _ q e _ (hG.decay ha) (insertNth_pos e hL (cube_pos hu)),
      (one_mul _).symm⟩, ?_⟩
  rw [positionIntegral_side]
  simp only [← hm]
  exact ⟨Decay.rectFace_upper_integrable G q (hG.decay ha) hd e hL,
    (hG.decay ha).upper_bound G q e hd hL⟩

end Edges
end Graph

/-- The integrand of a single vertex. There are no times. -/
def vertexKernel (_ : Fin 0 → ℝ) (_ : Fin 1 → Space H T) : Grassmann (PosDir 1 H T) →ₗ[ℂ] ℂ :=
  coeff ∅ ∘ₗ fibreMap 1 0 H T ∘ₗ posEmbed.toLinearMap

theorem regular_vertex (L : ℝ) : Regular L (allPositions 1 H T) vertexKernel :=
  .of_eq (s := 0) (by norm_num) (r := .id ℝ _) (fun _ => rfl) fun {a} ha =>
    ⟨1, fun _ => vertexIntegral a, fun _ _ => ⟨vertex_integrable ha, (one_mul _).symm⟩,
      Integrable.of_finite, ‖vertexIntegral a‖, fun _ _ => by simp⟩

namespace TestIntegral

variable (d : TestIntegral H T) (hd : 0 < H+T) {L : ℝ} (hL : 0 < L)
  {a : TestForm d.size H T} (ha : IsTestData a)
  {f : ℕ → (Fin d.size → Space H T) → ℂ} {g : (Fin d.size → Space H T) → ℂ} (hf : LocalLimit f g)
include hd hL ha hf

/-- **The value and the anomaly are continuous in the test form.** -/
theorem form_limit :
    Tendsto (fun i => d.formValue L (weightTest a (f i))) atTop
        (𝓝 (d.formValue L (weightTest a g))) ∧
      Tendsto (fun i => d.formAnomaly L (weightTest a (f i))
        (Form.d (posFrame _ _ _) (weightTest a (f i)))) atTop
          (𝓝 (d.formAnomaly L (weightTest a g) (Form.d (posFrame _ _ _) (weightTest a g)))) := by
  cases d with
  | vertex _ _ =>
    dsimp only [size] at a f g ha hf ⊢
    have h1 (b : TestForm 1 H T) :
        timeIntegral L (allPositions 1 H T) vertexKernel b = vertexIntegral b :=
      integral_cube_none (L := L) fun _ => vertexIntegral b
    simp only [formValue, formAnomaly, ← h1]
    exact ⟨(regular_vertex L).limit hL ha hf,
      (((regular_vertex L).limit_d hL ha hf).const_mul _).neg⟩
  | edges G hG _ _ q =>
    dsimp only [size] at a f g ha hf ⊢
    have h1 := G.regular_top q hG hd hL
    have h2 (b) : timeIntegral L (allPositions _ H T) (G.topKernel q) b = G.WL b q L := by
      rw [timeIntegral, G.positionIntegral_top]
      rfl
    have h3 (e) := (G.regular_side q hG hd hL e).limit hL ha hf
    simp only [timeIntegral, G.positionIntegral_side] at h3
    simp only [formValue, formAnomaly, ← h2]
    exact ⟨h1.limit hL ha hf,
      (tendsto_finsetSum _ fun e _ => h3 e).sub ((h1.limit_d hL ha hf).const_mul _)⟩

/-- **The value is continuous in the test form.** -/
theorem formValue_limit : Tendsto (fun i => d.formValue L (weightTest a (f i))) atTop
    (𝓝 (d.formValue L (weightTest a g))) := (d.form_limit hd hL ha hf).1

/-- **The anomaly is continuous in the test form.** -/
theorem formAnomaly_limit : Tendsto (fun i => d.formAnomaly L (weightTest a (f i))
      (Form.d (posFrame _ _ _) (weightTest a (f i)))) atTop
    (𝓝 (d.formAnomaly L (weightTest a g) (Form.d (posFrame _ _ _) (weightTest a g)))) :=
  (d.form_limit hd hL ha hf).2

end TestIntegral
end HTProof
end

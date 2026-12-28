module

public import HTProof.Universal.Wall.FormValues
public import HTProof.Universal.Wall.WickValues
public import HTProof.Universal.DefectBulkLimit

/-!
# The values of graphs in the order of Wick's theorem

Layer U, for statement D13 of `SPEC.md`. The value and the anomaly of a graph with vertices of both
kinds (`Diagram`), and of a graph with bulk vertices only (`TestIntegral`), are written with the
integrals `fixedValue` and `fixedFace`, first at fixed times of the edges and then integrated over
the times. In the second case the set of the vertices on the wall is empty. All this holds for any
form in place of the test form.

* The value is `fixedValue` integrated over the times, times the sign `mixedOrder` or `wickOrder`
  (`Diagram.formValue_wick`, `TestIntegral.value_wick`, and `TestIntegral.point_wick` for a single
  vertex).
* The anomaly is `wickAnomaly` times the sign `mixedMaster` or `masterOrder` and the sign of the
  number of the directions of the positions (`Diagram.formAnomaly_wick`,
  `TestIntegral.anomaly_wick`).

So for both kinds of graphs the value and the anomaly are, up to constant factors, those of one
connected graph in the order of Wick's theorem (`IsWick`). A linear or continuous dependence on the
test form is proved for the latter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory GraphDir
open scoped Classical

/-- `V` and `A` are, up to constant factors, the value and the anomaly of one connected graph with
at least one vertex in the bulk, in the order of Wick's theorem, as functions of the test form and
of the form for its differential. -/
def IsWick {h t n : ℕ} (L : ℝ) (V : TestForm n (h+0) (t+1) → ℂ)
    (A : TestForm n (h+0) (t+1) → TestForm n (h+0) (t+1) → ℂ) : Prop :=
  ∃ (m k : ℕ) (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)) (c c' : ℂ), G.Connected ∧ E ⊆ G.edgeSet D ∧ Dᶜ.Nonempty ∧
      (∀ b, V b = c * ∫ x in cube m L, fixedValue D G E u b x) ∧
        ∀ b b', A b b' = c' * wickAnomaly D G E u b b' L

/-! ### Vertices of both kinds -/

namespace Diagram

variable {h t : ℕ} (d : Diagram h t 0 1) (b b' : TestForm d.n (h+0) (t+1)) {L : ℝ} (hL : 0 < L)

/-- **The value at fixed times.** -/
theorem fixed_value {x : Times (d.m+1)} (hx : ∀ e, 0 < x e) : mixedOrder d.D d.E h t 0 1 *
      integratePos (Intrinsic.density d.D d.G d.E h t 0 1 d.q b Finset.univ) x =
    fixedValue d.D d.G d.E d.q b x := by
  rw [integratePos, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z =>
    mixedOrder_density d.D d.G d.E d.q b (z := (z, x)) hx)

/-- **An upper face at fixed times.** -/
theorem fixed_face (e : Fin (d.m+1)) {x : Times (d.m+1)} (hx : ∀ e, 0 < x e) :
    mixedMaster d.D d.E h t 0 1 * (d.faceSign e * integratePos
        (Intrinsic.density d.D d.G d.E h t 0 1 d.q b (Finset.univ.erase e)) x) =
      (-1) ^ d.positionDegree *
        ((-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree d.E h t 0 1) j) *
          ∫ z, wickDensity d.D d.G d.q b (facePart d.D d.G d.E h t 0 1 e) (z, x)) := by
  simp only [integratePos, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h1 (y : Grassmann (Dir d.D (d.m+1) h t 0 1)) :
      d.faceSign e * coeff (output d.D h t 0 1 (Finset.univ.erase e)) y =
        (-1) ^ totalWidth d.D h t 0 1 * coeff Finset.univ (θ (clockDir d.D h t 0 1 e) * y) := by
    rw [faceSign, d.erase, mul_assoc]
    refine congrArg (_ * ·) ?_
    rw [coeff_univ_θ_mul (clockDir d.D h t 0 1 e)]
    congr!
  have h2 := mixedMaster_coeff d.D d.G d.E (x := ambient d.D (z, x)) hx
    (b (ambient d.D (z, x)).1) e
  rw [← h1] at h2
  simp only [Intrinsic.density, wickDensity]
  change _ = (-1) ^ totalWidth d.D h t 0 1 * _
  linear_combination (normalization d.D h 0 * d.G.lift.zFactor d.q (ambient d.D (z, x))) * h2

/-- The value of the graph for the form `b` in place of the test form. -/
def formValue (L : ℝ) (b : TestForm d.n (h+0) (t+1)) : ℂ :=
  value (Intrinsic.density d.D d.G d.E h t 0 1 d.q b Finset.univ) L

/-- The anomaly of the graph for the form `b` in place of the test form and the form `b'` in place
of its differential. -/
def formAnomaly (L : ℝ) (b b' : TestForm d.n (h+0) (t+1)) : ℂ :=
  (∑ e, ∫ x in cube d.m L, face (d.faceSign e)
    (Intrinsic.density d.D d.G d.E h t 0 1 d.q b (Finset.univ.erase e)) e L x) -
      (-1 : ℂ)^d.positionDegree * d.formValue L b'

/-- **The value of a graph in the order of Wick's theorem.** -/
theorem formValue_wick : mixedOrder d.D d.E h t 0 1 * d.formValue L b =
    ∫ x in cube (d.m+1) L, fixedValue d.D d.G d.E d.q b x := by
  rw [formValue, value, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_cube _ L) fun x hx => d.fixed_value b (cube_pos hx)

include hL in
/-- **The anomaly of a graph in the order of Wick's theorem.** -/
theorem formAnomaly_wick : mixedMaster d.D d.E h t 0 1 * d.formAnomaly L b b' =
    (-1) ^ d.positionDegree * wickAnomaly d.D d.G d.E d.q b b' L := by
  have h1 (e : Fin (d.m+1)) : mixedMaster d.D d.E h t 0 1 * ∫ x in cube d.m L, face (d.faceSign e)
        (Intrinsic.density d.D d.G d.E h t 0 1 d.q b (Finset.univ.erase e)) e L x =
      (-1) ^ d.positionDegree *
        ((-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree d.E h t 0 1) j) *
          ∫ x in cube d.m L, fixedFace d.D d.G d.E d.q b e L x) := by
    simp only [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_cube _ L) fun x hx =>
      d.fixed_face b e (insertNth_pos e hL (cube_pos hx))
  rw [formAnomaly, wickAnomaly, ← formValue_wick, mul_sub, Finset.mul_sum,
    Finset.sum_congr rfl fun e _ => h1 e, wickFaces, ← Finset.mul_sum, mixedMaster_eq]
  ring

variable (M M' : FormMap (h+0) (t+1))

include hL in
theorem isWick : IsWick L (d.formValue L) (d.formAnomaly L) := by
  have h1 : mixedOrder d.D d.E h t 0 1 ≠ 0 := by simp [mixedOrder, wickPhase]
  have h2 : mixedMaster d.D d.E h t 0 1 ≠ 0 := by simp [mixedMaster, wickPhase]
  refine ⟨_, _, d.D, d.G, d.E, d.q, _, (mixedMaster d.D d.E h t 0 1)⁻¹ * (-1) ^ d.positionDegree,
    d.connected, d.allowed, d.unmarked, fun b =>
      (eq_inv_mul_iff_mul_eq₀ h1).mpr (d.formValue_wick b), fun b b' => ?_⟩
  rw [mul_assoc]
  exact (eq_inv_mul_iff_mul_eq₀ h2).mpr (d.formAnomaly_wick b b' hL)

theorem value_wick : mixedOrder d.D d.E h t 0 1 * d.valueWith M L =
    ∫ x in cube (d.m+1) L, fixedValue d.D d.G d.E d.q (M _ d.a) x := d.formValue_wick (M _ d.a)

theorem anomaly_wick (hL : 0 < L) : mixedMaster d.D d.E h t 0 1 * d.anomalyWith M M' L =
    (-1) ^ d.positionDegree * wickAnomaly d.D d.G d.E d.q (M _ d.a) (M' _ d.a) L :=
  d.formAnomaly_wick (M _ d.a) (M' _ d.a) hL

end Diagram

/-! ### Bulk vertices only -/

variable {n m k h t : ℕ} (u : Fin k → Fin m × Fin (h+0)) (b : TestForm n (h+0) (t+1))

/-- The form of a bulk graph, projected to the differentials of a graph without wall vertices. -/
theorem top_bulk (G : Graph n m) {x : Times m} (hx : ∀ e, 0 < x e)
    (z : JointSpace n (emptySet n)ᶜ.card h t 0 1)
    (F : Grassmann (Dir (emptySet n) m h t 0 1) →ₗ[ℂ] Grassmann (Dir (emptySet n) m h t 0 1)) :
    normalization (emptySet n) h 0 * coeff Finset.univ (F (ExteriorAlgebra.map
        (proj (emptySet n) m h t 0 1) (Defect.source G u b (ambient (emptySet n) (z, x))))) =
      normalization (emptySet n) h 0 * G.lift.zFactor u (ambient (emptySet n) (z, x)) *
        coeff Finset.univ (F (pullForm (emptySet n) m h t 0 1 (b (ambient (emptySet n) (z, x)).1) *
          product (emptySet n) G ∅ h t 0 1 0 (ambient (emptySet n) (z, x)))) := by
  rw [Defect.projected _ _ _ _ _ hx, no_intrinsic, map_smul, map_smul, smul_eq_mul, mul_assoc]

/-- **The value of a bulk graph at fixed times.** -/
theorem bulk_value (G : Graph n m) {x : Times m} (hx : ∀ e, 0 < x e) :
    fixedValue (emptySet n) G ∅ u b x =
      wickOrder (h+0+(t+1)) m * coeff Finset.univ (G.wD b u x) := by
  have h1 : coeff Finset.univ (G.wD b u x) = ∫ y : Positions n (h+0) (t+1),
      Defect.top (emptySet n) m h t 0 1 (Defect.source G u b (y, x)) := by
    rw [wD_eq_wA, wA, fibreIntegral_eq_fibre, Form.fibre, Grassmann.coeff_integral]
    exact integral_congr_ae (.of_forall fun y => (top_empty _).symm)
  rw [h1, ← bulk_integral (h := h) (t := t) (r := 0) (s := 1), ← integral_const_mul,
    ← (mixedSigns_bulk (n := n) (m := m) h t 0 1).1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h2 := top_bulk u b G hx z LinearMap.id
  have h3 := mixedOrder_coeff (emptySet n) G ∅ (x := ambient (emptySet n) (z, x)) hx
    (b (ambient (emptySet n) (z, x)).1)
  simp only [LinearMap.id_apply] at h2
  change wickDensity _ G u b _ (z, x) = mixedOrder (emptySet n) ∅ h t 0 1 *
    (normalization (emptySet n) h 0 * coeff Finset.univ (ExteriorAlgebra.map
      (proj (emptySet n) m h t 0 1) (Defect.source G u b (ambient (emptySet n) (z, x)))))
  rw [h2, wickDensity, ← h3]
  ring

/-- The number of the directions of the positions in the bulk. -/
theorem totalWidth_bulk (h t n : ℕ) : totalWidth (emptySet n) h t 0 1 = (h+0+(t+1))*n := by
  simp [totalWidth, emptySet]
  ring

/-- **An upper face of a bulk graph at fixed times.** -/
theorem bulk_face (G : Graph n (m+1)) (u : Fin k → Fin (m+1) × Fin (h+0)) (e : Fin (m+1))
    {x : Times (m+1)} (hx : ∀ e, 0 < x e) :
    masterOrder (h+0+(t+1)) (m+1) * coeff Finset.univ (θ e * G.wD b u x) =
      (-1 : ℂ) ^ totalWidth (emptySet n) h t 0 1 *
        ((-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree (∅ : Finset (Fin (m+1))) h t 0 1) j) *
          ∫ z, wickDensity (emptySet n) G u b (facePart (emptySet n) G ∅ h t 0 1 e) (z, x)) := by
  have h1 : coeff Finset.univ (θ e * G.wD b u x) = ∫ y : Positions n (h+0) (t+1),
      (-1 : ℂ) ^ totalWidth (emptySet n) h t 0 1 *
        Defect.top (emptySet n) (m+1) h t 0 1
          (θ (GraphDir.time e) * Defect.source G u b (y, x)) := by
    rw [wD_eq_wA, wA, fibreIntegral_eq_fibre, Form.fibre, marked_integral]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [time_fibre, map_smul, smul_eq_mul, top_empty, totalWidth_bulk]
    rfl
  rw [h1, ← bulk_integral (h := h) (t := t) (r := 0) (s := 1), ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul,
    ← (mixedSigns_bulk (n := n) (m := m+1) h t 0 1).2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h2 := top_bulk u b G hx z (LinearMap.mulLeft ℂ (θ (clockDir (emptySet n) h t 0 1 e)))
  have h3 := mixedMaster_coeff (emptySet n) G ∅ (x := ambient (emptySet n) (z, x)) hx
    (b (ambient (emptySet n) (z, x)).1) e
  have h4 : ExteriorAlgebra.map (proj (emptySet n) (m+1) h t 0 1) (θ (GraphDir.time e)) =
      θ (clockDir (emptySet n) h t 0 1 e) :=
    (ExteriorAlgebra.map_apply_ι _ _).trans (projected_θ (emptySet n) (m := m+1) (h := h) (t := t)
      (r := 0) (s := 1) (clockDir (emptySet n) h t 0 1 e)).symm
  simp only [LinearMap.mulLeft_apply] at h2
  change mixedMaster (emptySet n) ∅ h t 0 1 * ((-1 : ℂ) ^ totalWidth (emptySet n) h t 0 1 *
    (normalization (emptySet n) h 0 * coeff Finset.univ (ExteriorAlgebra.map
      (proj (emptySet n) (m+1) h t 0 1) (θ (GraphDir.time e) *
        Defect.source G u b (ambient (emptySet n) (z, x)))))) = _
  rw [map_mul, h4, h2]
  dsimp only
  rw [wickDensity]
  linear_combination (normalization (emptySet n) h 0 *
    G.lift.zFactor u (ambient (emptySet n) (z, x))) * h3

/-- The value of the graph with one bulk vertex. -/
theorem point_value (b : TestForm 1 (h+0) (t+1)) (x : Times 0) :
    fixedValue (emptySet 1) pointGraph ∅ (Fin.elim0 : Fin 0 → Fin 0 × Fin (h+0)) b x =
      vertexIntegral b := by
  rw [bulk_value _ _ _ fun e => e.elim0, vertexIntegral_eq, wickOrder_zero, one_mul,
    Finset.univ_eq_empty, Subsingleton.elim x 0]

end HTProof.Graph.Defect.Intrinsic

namespace HTProof.TestIntegral
open Grassmann MeasureTheory Graph.Defect Graph.Defect.Intrinsic
open scoped Classical

variable {h t n m k : ℕ} {L : ℝ} (G : Graph n (m+1)) (q : Fin k → Fin (m+1) × Fin (h+0))

/-- The graph with one bulk vertex in the order of Wick's theorem. -/
theorem point_wick (b : TestForm 1 (h+0) (t+1)) : ∫ x in cube 0 L,
    fixedValue (emptySet 1) pointGraph ∅ (Fin.elim0 : Fin 0 → Fin 0 × Fin (h+0)) b x =
      vertexIntegral b := by
  rw [integral_cube_none, point_value]

/-- **The value of a bulk graph in the order of Wick's theorem.** -/
theorem value_wick (b : TestForm n (h+0) (t+1)) : wickOrder (h+0+(t+1)) (m+1) * G.WL b q L =
    ∫ x in cube (m+1) L, fixedValue (emptySet n) G ∅ q b x := by
  rw [Graph.WL, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_cube _ L) fun x hx =>
    (bulk_value q b G (cube_pos hx)).symm

/-- **The anomaly of a bulk graph in the order of Wick's theorem.** -/
theorem anomaly_wick (hL : 0 < L) (b b' : TestForm n (h+0) (t+1)) : masterOrder (h+0+(t+1)) (m+1) *
      ((∑ e, ∫ x in cube m L, coeff Finset.univ
        (θ e * G.wD b q (Fin.insertNth (α := fun _ => ℝ) e L x))) -
          (-1 : ℂ) ^ ((h+0+(t+1))*n) * G.WL b' q L) =
    (-1) ^ totalWidth (emptySet n) h t 0 1 * wickAnomaly (emptySet n) G ∅ q b b' L := by
  have h1 (e : Fin (m+1)) : masterOrder (h+0+(t+1)) (m+1) * ∫ x in cube m L, coeff Finset.univ
        (θ e * G.wD b q (Fin.insertNth (α := fun _ => ℝ) e L x)) =
      (-1) ^ totalWidth (emptySet n) h t 0 1 *
        ((-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree (∅ : Finset (Fin (m+1))) h t 0 1) j) *
          ∫ x in cube m L, fixedFace (emptySet n) G ∅ q b e L x) := by
    simp only [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_cube _ L) fun x hx =>
      bulk_face b G q e (insertNth_pos e hL (cube_pos hx))
  have h2 := mixedSigns_bulk (n := n) (m := m+1) h t 0 1
  rw [wickAnomaly, ← value_wick, mul_sub, Finset.mul_sum, Finset.sum_congr rfl fun e _ => h1 e,
    wickFaces, ← Finset.mul_sum, ← h2.1, ← h2.2, mixedMaster_eq, totalWidth_bulk]
  ring

theorem isWick (hL : 0 < L) (d : TestIntegral (h+0) (t+1)) :
    IsWick L (d.formValue L) (d.formAnomaly L) := by
  have h0 (n : ℕ) : (emptySet (n+1))ᶜ.Nonempty := ⟨0, by simp [emptySet]⟩
  cases d with
  | vertex a ha =>
    refine ⟨0, 0, emptySet 1, pointGraph, ∅, Fin.elim0, 1, -(-1) ^ (h+0+(t+1)), point_connected,
      Finset.empty_subset _, h0 0, fun b => ((one_mul _).trans (point_wick b)).symm, fun b b' => ?_⟩
    have h1 := congrArg ((-1 : ℂ) ^ 0 * ·) (point_wick (L := L) b')
    refine Eq.trans ?_ (congrArg (-(-1 : ℂ) ^ (h+0+(t+1)) * ·) ((zero_add _).trans h1).symm)
    change -((-1 : ℂ) ^ (h+0+(t+1)) * vertexIntegral b') = _
    ring
  | @edges n m k G hG a ha q =>
    have h1 : wickOrder (h+0+(t+1)) (m+1) ≠ 0 := by simp [wickOrder]
    have h2 : masterOrder (h+0+(t+1)) (m+1) ≠ 0 := by simp [masterOrder]
    refine ⟨_, _, emptySet (n+1), G, ∅, q, _,
      (masterOrder (h+0+(t+1)) (m+1))⁻¹ * (-1) ^ totalWidth (emptySet (n+1)) h t 0 1, hG,
      Finset.empty_subset _, h0 n, fun b => (eq_inv_mul_iff_mul_eq₀ h1).mpr (value_wick G q b),
      fun b b' => ?_⟩
    rw [mul_assoc]
    exact (eq_inv_mul_iff_mul_eq₀ h2).mpr (anomaly_wick G q hL b b')

end HTProof.TestIntegral
end

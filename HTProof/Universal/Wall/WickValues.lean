module

public import HTProof.Universal.Wall.FormIntegrals
public import HTProof.Universal.IntrinsicFibre
public import HTProof.Universal.IntrinsicWickIntegral

/-!
# The value and the anomaly of a graph in the order of Wick's theorem

Layer U, for statement D13 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)`, and the wall is where the last
real coordinate is zero. A graph `G` has the vertices `D` on the wall, the edges `E` of the fields
on the wall, the holomorphic derivatives `u` on its edges, and the test form `b`. It may have no
vertices on the wall and no edges.

At fixed times of the edges `fixedValue` is the integral over the positions of the product of the
propagators of the edges, in their order, times `b`. On an upper face one edge carries the heat
kernel at the time `L` (`fixedFace`). The integral of `fixedValue` over the cube of times is the
value of the graph, up to a sign which depends on the graph and not on `b`. With such a sign the
anomaly is `wickAnomaly`: the sum over the edges of the upper faces, plus the value for a form `b'`
which is taken for the differential of `b`. In the definitions of the value and of the anomaly in
the library the forms have another order. `WickOrder.lean` compares the two.

`ValueConverges` and `FaceConverges` say that these integrals converge absolutely, first in the
positions and then in the times. Then they are linear in the test form (`fixedValue_sum`,
`fixedFace_sum`, `wickFaces_sum`). For test data the integrals over the positions converge at all
positive times (`wickDensity_integrable`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph.Defect.Intrinsic
open Grassmann MeasureTheory
open scoped Classical

theorem sign_square (j : ℕ) : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-! ### The integrals over the positions for test data -/

section Fibre

variable {n m k h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m} {E : Finset (Fin m)}
  {u : Fin k → Fin m × Fin (h+r)} {a : TestForm n (h+r) (t+s)}

attribute [local instance] jointBorel jointHaar

/-- Every linear functional of the form of a connected graph is integrable over the positions. -/
theorem functional_integrable (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (ha : IsTestData a)
    (F : Grassmann (Dir D m h t r s) →ₗ[ℂ] ℂ) {x : Times m} (hx : ∀ e, 0 < x e) :
    Integrable fun z : JointSpace n Dᶜ.card h t r s => normalization D h r *
      G.lift.zFactor u (ambient D (z, x)) *
        F (pullForm D m h t r s (a (ambient D (z, x)).1) *
          product D G E h t r s 0 (ambient D (z, x))) := by
  have hh := gauss G E u a hg ha (F ∘ₗ (ExteriorAlgebra.map (proj D m h t r s)).toLinearMap)
  have hi := ((hh.restrict_fibre (merge D h t r s) (merge_norm D)).fibreDominated
    (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes hx).integrable
  refine (hi.const_mul (normalization D h r)).congr (.of_forall fun z => ?_)
  change _ * F (ExteriorAlgebra.map _ (source G E u a (ambient D (z, x)))) = _
  rw [projected D G E u a hE (z, x) hx, map_smul, smul_eq_mul]
  exact (mul_assoc _ _ _).symm

/-- **Absolute convergence at fixed times**, with the propagators on all edges, and with the heat
kernel on one of them. -/
theorem wickDensity_integrable (hg : G.Connected) (hE : E ⊆ G.edgeSet D) (ha : IsTestData a)
    {x : Times m} (hx : ∀ e, 0 < x e) :
    (Integrable fun z : JointSpace n Dᶜ.card h t r s =>
      wickDensity D G u a (propagatorPart D G E h t r s) (z, x)) ∧
    ∀ e, Integrable fun z : JointSpace n Dᶜ.card h t r s =>
      wickDensity D G u a (facePart D G E h t r s e) (z, x) := by
  refine ⟨?_, fun e => ?_⟩
  · refine (functional_integrable (u := u) hg hE ha
      (mixedOrder D E h t r s • coeff Finset.univ) hx).congr (.of_forall fun z => ?_)
    dsimp only
    rw [wickDensity, ← mixedOrder_coeff D G E (x := ambient D (z, x)) hx]
    rfl
  · refine (functional_integrable (u := u) hg hE ha ((mixedMaster D E h t r s *
      (-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree E h t r s) j)) •
        (coeff Finset.univ ∘ₗ LinearMap.mulLeft ℂ (θ (clockDir D h t r s e)))) hx).congr
          (.of_forall fun z => ?_)
    have h1 := mixedMaster_coeff D G E (x := ambient D (z, x)) hx (a (ambient D (z, x)).1) e
    simp only [wickDensity, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      smul_eq_mul]
    refine congrArg₂ (· * ·) rfl ?_
    generalize coeff (Finset.univ : Finset (Dir D m h t r s)) _ = c at h1 ⊢
    generalize coeff (output D h t r s ∅) _ = c' at h1 ⊢
    generalize totalWidth D h t r s = N at h1
    generalize ∑ j ∈ Finset.Iio e, reduced (edgeDegree E h t r s) j = i at h1 ⊢
    linear_combination (-1 : ℂ) ^ N * (-1) ^ i * h1 + (c' * (-1) ^ i * (-1) ^ i -
      mixedMaster D E h t r s * (-1) ^ i * c) * sign_square N + c' * sign_square i

end Fibre

/-! ### Values, upper faces and anomalies -/

section Values

variable {n m k h t : ℕ}

/-- The integrand `wickDensity` as a linear function of the test form at the configuration of the
vertices, for forms `f e` on the edges. -/
def wickKernel (D : Finset (Fin n)) (G : Graph n m) (u : Fin k → Fin m × Fin (h+0))
    (f : Fin m → Form (X n m h t 0 1) (Dir D m h t 0 1)) (x : Times m)
    (z : JointSpace n Dᶜ.card h t 0 1) : Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ :=
  (normalization D h 0 * G.lift.zFactor u (ambient D (z, x))) • (coeff (output D h t 0 1 ∅) ∘ₗ
    LinearMap.mulLeft ℂ (List.ofFn fun e => f e (ambient D (z, x))).prod ∘ₗ
      (pullForm D m h t 0 1).toLinearMap)

/-- **The integral over the positions**, at fixed times, with the propagators on all edges. -/
def fixedValue (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)) (b : TestForm n (h+0) (t+1)) (x : Times m) : ℂ :=
  ∫ z, wickDensity D G u b (propagatorPart D G E h t 0 1) (z, x)

/-- **The integral over the positions on an upper face**, where the edge `e` carries the heat kernel
at the time `L`. -/
def fixedFace (D : Finset (Fin n)) (G : Graph n (m+1)) (E : Finset (Fin (m+1)))
    (u : Fin k → Fin (m+1) × Fin (h+0)) (b : TestForm n (h+0) (t+1)) (e : Fin (m+1)) (L : ℝ)
    (x : Times m) : ℂ :=
  ∫ z, wickDensity D G u b (facePart D G E h t 0 1 e) (z, Fin.insertNth (α := fun _ => ℝ) e L x)

/-- Absolute convergence of the integrals over the positions and over the times. -/
abbrev ValueConverges (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)) (b : TestForm n (h+0) (t+1)) (L : ℝ) : Prop :=
  Integrates L (merge D h t 0 1) (wickKernel D G u (propagatorPart D G E h t 0 1)) b

/-- Absolute convergence of the integrals over the positions and over the times of an upper face. -/
abbrev FaceConverges (D : Finset (Fin n)) (G : Graph n (m+1)) (E : Finset (Fin (m+1)))
    (u : Fin k → Fin (m+1) × Fin (h+0)) (b : TestForm n (h+0) (t+1)) (L : ℝ) (e : Fin (m+1)) :
    Prop :=
  Integrates L (merge D h t 0 1) (fun x => wickKernel D G u (facePart D G E h t 0 1 e)
    (Fin.insertNth (α := fun _ => ℝ) e L x)) b

/-- **The sum over the upper faces**, with the signs of Wick's theorem. -/
def wickFaces (D : Finset (Fin n)) : ∀ {m : ℕ}, Graph n m → Finset (Fin m) →
    (Fin k → Fin m × Fin (h+0)) → TestForm n (h+0) (t+1) → ℝ → ℂ
  | 0, _, _, _, _, _ => 0
  | m+1, G, E, u, b, L => ∑ e, (-1) ^ (∑ j ∈ Finset.Iio e, reduced (edgeDegree E h t 0 1) j) *
      ∫ x in cube m L, fixedFace D G E u b e L x

/-- **The anomaly in the order of Wick's theorem**, without the sign from the positions: the upper
faces for the test form `b`, and the value for the form `b'` in place of its differential. -/
def wickAnomaly (D : Finset (Fin n)) {m : ℕ} (G : Graph n m) (E : Finset (Fin m))
    (u : Fin k → Fin m × Fin (h+0)) (b b' : TestForm n (h+0) (t+1)) (L : ℝ) : ℂ :=
  wickFaces D G E u b L + (-1) ^ (∑ j, reduced (edgeDegree E h t 0 1) j) *
    ∫ x in cube m L, fixedValue D G E u b' x

variable {D : Finset (Fin n)} {L : ℝ} {I : Type} {S : Finset I} (c : I → ℂ)
  {b : I → TestForm n (h+0) (t+1)}

/-- **The value is linear** in the test form. -/
theorem fixedValue_sum {G : Graph n m} {E : Finset (Fin m)} {u : Fin k → Fin m × Fin (h+0)}
    (hb : ∀ i ∈ S, ValueConverges D G E u (b i) L) :
    ValueConverges D G E u (∑ i ∈ S, c i • b i) L ∧
      (∀ x ∈ cube m L, fixedValue D G E u (∑ i ∈ S, c i • b i) x =
        ∑ i ∈ S, c i * fixedValue D G E u (b i) x) ∧
      ∫ x in cube m L, fixedValue D G E u (∑ i ∈ S, c i • b i) x =
        ∑ i ∈ S, c i * ∫ x in cube m L, fixedValue D G E u (b i) x :=
  Integrates.sum c hb

variable {G : Graph n (m+1)} {E : Finset (Fin (m+1))} {u : Fin k → Fin (m+1) × Fin (h+0)}

/-- **An upper face is linear** in the test form. -/
theorem fixedFace_sum {e : Fin (m+1)} (hb : ∀ i ∈ S, FaceConverges D G E u (b i) L e) :
    FaceConverges D G E u (∑ i ∈ S, c i • b i) L e ∧
      (∀ x ∈ cube m L, fixedFace D G E u (∑ i ∈ S, c i • b i) e L x =
        ∑ i ∈ S, c i * fixedFace D G E u (b i) e L x) ∧
      ∫ x in cube m L, fixedFace D G E u (∑ i ∈ S, c i • b i) e L x =
        ∑ i ∈ S, c i * ∫ x in cube m L, fixedFace D G E u (b i) e L x :=
  Integrates.sum c hb

/-- **The sum over the upper faces is linear** in the test form. -/
theorem wickFaces_sum (hb : ∀ i ∈ S, ∀ e, FaceConverges D G E u (b i) L e) :
    wickFaces D G E u (∑ i ∈ S, c i • b i) L = ∑ i ∈ S, c i * wickFaces D G E u (b i) L := by
  simp only [wickFaces, fun e => (fixedFace_sum c fun i hi => hb i hi e).2.2, Finset.mul_sum,
    mul_left_comm (c _)]
  exact Finset.sum_comm

end Values

end HTProof.Graph.Defect.Intrinsic
end

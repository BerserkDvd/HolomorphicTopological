module

public import HTProof.Universal.IntrinsicFlux
public import HTProof.Universal.IntrinsicStokes
public import HTProof.Universal.UpperFaces

/-!
# Values of graphs with modified test forms

Layer U, for statement D13 of `SPEC.md`. The value and the anomaly of a graph are defined by
integrals which make sense for test forms which are not smooth. Here the test form `a` of a graph is
replaced by another form `M a` (`FormMap`). In the anomaly the differential of `a` is replaced by a
second form `M' a`. So one can multiply test forms by functions with a jump, and say which part of
the differential is meant (`weightMap`, `weightDifferential`). There are the values and anomalies
`valueWith` and `anomalyWith`, and `regulatedWith` and `regulatedAnomalyWith` for times between a
cut-off `ε` and `L`, for graphs with bulk vertices only (`TestIntegral`) and for graphs with
vertices of both kinds (`Diagram`). As functions of the forms themselves they are `formValue` and
`formAnomaly`.

For a wall in `ℂ^h × ℝ^(t+1)`, where the last real coordinate, the `height`, is zero, `stepMap s`
multiplies a test form with one step function for every vertex. If `s v` is one above the wall and
zero below it, the vertex `v` is integrated over the upper half space.
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory
open scoped Classical

/-- A map of test forms, for every number of vertices. -/
abbrev FormMap (H T : ℕ) := ∀ n : ℕ, TestForm n H T → TestForm n H T

variable {H T : ℕ}

/-- The identity. -/
def FormMap.id : FormMap H T := fun _ a => a

/-- The differential. -/
def FormMap.d : FormMap H T := fun n a => Form.d (posFrame n H T) a

/-- The test form times a function for every vertex. The vertices are numbered by all natural
numbers, and only the numbers of the vertices of the graph matter. -/
def weightMap (W : ℕ → Space H T → ℂ) : FormMap H T :=
  fun n a x => (∏ v : Fin n, W v (x v)) • a x

/-- The differential of the form `weightMap W a`, where `ω v` is taken for the differential of the
function `W v`: its coefficients along the directions of the position of the vertex `v`. -/
def weightDifferential (W : ℕ → Space H T → ℂ) (ω : ℕ → Space H T → (Fin H ⊕ₗ Fin T) → ℂ) :
    FormMap H T := fun n a x =>
  (∏ v : Fin n, W v (x v)) • Form.d (posFrame n H T) a x +
    ∑ v : Fin n, (∏ v' ∈ Finset.univ.erase v, W v' (x v')) •
      ((∑ i, ω v (x v) i • Grassmann.θ (toLex (v, i))) * a x)

/-- If the functions are not differentiated, only the test form is. -/
theorem weightDifferential_zero (W : ℕ → Space H T → ℂ) (n : ℕ) (a : TestForm n H T) :
    weightDifferential W 0 n a = weightMap W n (Form.d (posFrame n H T) a) := by
  funext x
  simp only [weightDifferential, weightMap, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_mul, smul_zero, add_zero]

/-! ### Graphs with bulk vertices only -/

namespace TestIntegral

/-- The number of the vertices. -/
def size : TestIntegral H T → ℕ
  | vertex _ _ => 1
  | @edges _ _ n _ _ _ _ _ _ _ => n+1

/-- The test form of a graph. -/
def form : (d : TestIntegral H T) → TestForm d.size H T
  | vertex a _ => a
  | edges _ _ a _ _ => a

theorem form_test : (d : TestIntegral H T) → IsTestData d.form
  | vertex _ ha => ha
  | edges _ _ _ ha _ => ha

/-- The regulated value of a bulk graph with the test form `M a`. -/
def regulatedWith (M : FormMap H T) (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => vertexIntegral (M 1 a)
  | edges G _ a _ q => G.WD (M _ a) q ε L

/-- The value of a bulk graph with the test form `M a`. -/
def valueWith (M : FormMap H T) (L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => vertexIntegral (M 1 a)
  | edges G _ a _ q => G.WL (M _ a) q L

/-- The regulated anomaly of a bulk graph with the test form `M a`, where `M' a` is taken for its
differential: the upper faces minus the term with the differential. -/
def regulatedAnomalyWith (M M' : FormMap H T) (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => -((-1 : ℂ)^(H+T) * vertexIntegral (M' 1 a))
  | @edges _ _ n _ _ G _ a _ q => (∑ e, G.boxFaceD (M _ a) q ε L e L) -
      (-1 : ℂ)^((H+T)*(n+1)) * G.WD (M' _ a) q ε L

/-- The anomaly of a bulk graph with the test form `M a`, where `M' a` is taken for its
differential. -/
def anomalyWith (M M' : FormMap H T) (L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => -((-1 : ℂ)^(H+T) * vertexIntegral (M' 1 a))
  | @edges _ _ n m _ G _ a _ q => (∑ e, ∫ x in Graph.Defect.cube m L, Grassmann.coeff Finset.univ
        (Grassmann.θ e * G.wD (M _ a) q (Fin.insertNth (α := fun _ => ℝ) e L x))) -
      (-1 : ℂ)^((H+T)*(n+1)) * G.WL (M' _ a) q L

/-- The value of the graph for the form `b` in place of the test form. -/
def formValue (L : ℝ) : (d : TestIntegral H T) → TestForm d.size H T → ℂ
  | vertex _ _, b => vertexIntegral b
  | edges G _ _ _ q, b => G.WL b q L

/-- The anomaly of the graph for the form `b` in place of the test form and the form `b'` in place
of its differential. -/
def formAnomaly (L : ℝ) : (d : TestIntegral H T) → TestForm d.size H T → TestForm d.size H T → ℂ
  | vertex _ _, _, b' => -((-1 : ℂ)^(H+T) * vertexIntegral b')
  | @edges _ _ n m _ G _ _ _ q, b, b' => (∑ e, ∫ x in Graph.Defect.cube m L,
        Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD b q
          (Fin.insertNth (α := fun _ => ℝ) e L x))) -
      (-1 : ℂ)^((H+T)*(n+1)) * G.WL b' q L

theorem valueWith_eq (d : TestIntegral H T) (M : FormMap H T) (L : ℝ) :
    d.valueWith M L = d.formValue L (M _ d.form) := by cases d <;> rfl

theorem anomalyWith_eq (d : TestIntegral H T) (M M' : FormMap H T) (L : ℝ) :
    d.anomalyWith M M' L = d.formAnomaly L (M _ d.form) (M' _ d.form) := by cases d <;> rfl

/-- **For the test form itself the anomaly is the one of the library**, the sum of the terms at the
lower faces. -/
theorem anomalyWith_id (hd : 0 < H+T) {L : ℝ} (hL : 0 < L) (d : TestIntegral H T) :
    d.anomalyWith .id .d L = d.insertion L := by
  rw [d.insertion_split hd hL]
  cases d with
  | vertex a ha => exact (zero_sub _).symm
  | edges G hG a ha q => rfl

end TestIntegral

/-! ### Graphs with vertices of both kinds -/

namespace Graph.Defect.Intrinsic.Diagram

variable {h t r s : ℕ} (d : Diagram h t r s) (M M' : FormMap (h+r) (t+s))

/-- The integrand of a graph with vertices of both kinds and with the test form `M a`. -/
def densityWith := Intrinsic.density d.D d.G d.E h t r s d.q (M _ d.a) Finset.univ

/-- An upper face for the test form `M a`. -/
def upperWith (L : ℝ) (e : Fin (d.m+1)) :=
  face (d.faceSign e)
    (Intrinsic.density d.D d.G d.E h t r s d.q (M _ d.a) (Finset.univ.erase e)) e L

/-- The regulated value of a graph with vertices of both kinds and with the test form `M a`. -/
def regulatedWith (ε L : ℝ) : ℂ := regulated (d.densityWith M) L ε

/-- The value of a graph with vertices of both kinds and with the test form `M a`. -/
def valueWith (L : ℝ) : ℂ := value (d.densityWith M) L

/-- The regulated anomaly of a graph with vertices of both kinds and with the test form `M a`, where
`M' a` is taken for its differential. -/
def regulatedAnomalyWith (ε L : ℝ) : ℂ :=
  (∑ e, ∫ x in timeBox d.m ε L, d.upperWith M L e x) -
    (-1 : ℂ)^d.positionDegree * regulated (d.densityWith M') L ε

/-- The anomaly of a graph with vertices of both kinds and with the test form `M a`, where `M' a` is
taken for its differential. For the test form itself and its differential it is `d.anomaly L`, by
definition. -/
def anomalyWith (L : ℝ) : ℂ :=
  (∑ e, ∫ x in cube d.m L, d.upperWith M L e x) -
    (-1 : ℂ)^d.positionDegree * value (d.densityWith M') L

end Graph.Defect.Intrinsic.Diagram

/-! ### Step functions at a wall -/

variable {h t : ℕ}

/-- The coordinate normal to the wall. -/
def height (x : Space (h+0) (t+1)) : ℝ := x.2 (Fin.last t)

/-- The values of a step function for each vertex, below the wall (`false`) and above it (`true`).
-/
abbrev Steps := ℕ → Bool → ℂ

/-- The step functions as functions of the positions. -/
def Steps.weight (s : Steps) : ℕ → Space (h+0) (t+1) → ℂ := fun v x => s v (decide (0 < height x))

/-- **The test form times the step functions of the vertices.** -/
def stepMap (s : Steps) : FormMap (h+0) (t+1) := weightMap s.weight

/-- The differential of the test form times the step functions. The step functions are not
differentiated. -/
def stepDifferential (s : Steps) : FormMap (h+0) (t+1) := weightDifferential s.weight 0

theorem stepDifferential_eq {n : ℕ} (s : Steps) (a : TestForm n (h+0) (t+1)) :
    stepDifferential s n a = stepMap s n (Form.d (posFrame n (h+0) (t+1)) a) :=
  weightDifferential_zero s.weight n a

end HTProof
end

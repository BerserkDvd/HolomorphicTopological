module

public import HTProof.Universal.Wall.FormValues
public import HTProof.Universal.HeatFaceIntegrand

/-!
# Weights of the vertices which agree almost everywhere

Layer U, for statement D13 of `SPEC.md`. The test form of a graph is multiplied by functions `W v`
of the positions of the vertices `v`, which are not differentiated in the anomaly. Then the value
and the anomaly depend only on the product of these functions, almost everywhere in the positions
(`valueWith_weight`, `anomalyWith_weight`). For a graph with vertices on a wall, or on a defect of
higher codimension, only the positions matter in which these vertices are on the wall.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory
open scoped Classical

variable {H T : ℕ}

namespace TestIntegral

variable {W W' : ℕ → Space H T → ℂ} {c : ℕ → ℂ}
  (hW : ∀ n, ∀ᵐ x : Fin n → Space H T, ∏ v : Fin n, W v (x v) = c n * ∏ v : Fin n, W' v (x v))

include hW

theorem WL_weight {n m k : ℕ} (G : Graph n m) (a : TestForm n H T) (q : Fin k → Fin m × Fin H)
    (L : ℝ) : G.WL (weightMap W n a) q L = c n * G.WL (weightMap W' n a) q L := by
  have h1 (t : Fin m → ℝ) : G.heatTop (weightMap W n a) q t =
      c n * G.heatTop (weightMap W' n a) q t := by
    rw [G.heatTop_eq, G.heatTop_eq, ← integral_const_mul]
    refine integral_congr_ae ((hW n).mono fun x hx => ?_)
    simp only [Graph.heatPosition, weightMap, map_smul, smul_eq_mul, hx]
    ring
  change ∫ t in _, G.heatTop (weightMap W n a) q t = _ * ∫ t in _, G.heatTop (weightMap W' n a) q t
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall h1)

theorem face_weight {n m k : ℕ} (G : Graph n (m+1)) (a : TestForm n H T)
    (q : Fin k → Fin (m+1) × Fin H) (e : Fin (m+1)) (t : Fin (m+1) → ℝ) :
    Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD (weightMap W n a) q t) =
      c n * Grassmann.coeff Finset.univ (Grassmann.θ e * G.wD (weightMap W' n a) q t) := by
  rw [G.markedHeatPosition_coefficient, G.markedHeatPosition_coefficient, ← integral_const_mul]
  refine integral_congr_ae ((hW n).mono fun x hx => ?_)
  simp only [Graph.markedHeatPosition, weightMap, map_smul, smul_eq_mul, hx]
  ring

theorem vertex_weight (a : TestForm 1 H T) :
    vertexIntegral (weightMap W 1 a) = c 1 * vertexIntegral (weightMap W' 1 a) := by
  rw [vertexIntegral, vertexIntegral, ← integral_const_mul]
  refine integral_congr_ae ((hW 1).mono fun x hx => ?_)
  simp only [vertexDensity, weightMap, map_smul, smul_eq_mul, hx]
  ring

/-- **The value of a graph** depends only on the product of the weights almost everywhere. -/
theorem valueWith_weight (d : TestIntegral H T) (L : ℝ) : d.valueWith (weightMap W) L =
    c d.size * d.valueWith (weightMap W') L := by
  cases d with
  | vertex a ha => exact vertex_weight hW a
  | edges G hg a ha q => exact WL_weight hW G a q L

/-- **The anomaly of a graph** depends only on the product of the weights almost everywhere. -/
theorem anomalyWith_weight (d : TestIntegral H T) (L : ℝ) :
    d.anomalyWith (weightMap W) (weightDifferential W 0) L =
      c d.size * d.anomalyWith (weightMap W') (weightDifferential W' 0) L := by
  cases d with
  | vertex a ha =>
    simp only [anomalyWith, weightDifferential_zero, vertex_weight hW, size]
    ring
  | edges G hg a ha q =>
    simp only [anomalyWith, weightDifferential_zero, WL_weight hW, face_weight hW,
      integral_const_mul, ← Finset.mul_sum, size]
    ring

end TestIntegral

namespace Graph.Defect.Intrinsic.Diagram

variable {h t r s : ℕ} (d : Diagram h t r s) {W W' : ℕ → Space (h+r) (t+s) → ℂ} {c : ℂ}
  (hW : ∀ᵐ z : JointSpace d.n d.Dᶜ.card h t r s, ∏ v : Fin d.n, W v (merge d.D h t r s z v) =
    c * ∏ v : Fin d.n, W' v (merge d.D h t r s z v))

include hW

theorem density_weight (a : TestForm d.n (h+r) (t+s)) (K : Finset (Fin (d.m+1)))
    (u : Times (d.m+1)) :
    integratePos (Intrinsic.density d.D d.G d.E h t r s d.q (weightMap W d.n a) K) u =
      c * integratePos (Intrinsic.density d.D d.G d.E h t r s d.q (weightMap W' d.n a) K) u := by
  rw [integratePos, integratePos, ← integral_const_mul]
  refine integral_congr_ae (hW.mono fun z hz => ?_)
  simp only [Intrinsic.density, weightMap, ambient, map_smul, smul_mul_assoc, smul_eq_mul, hz]
  ring

/-- **The value of a graph with vertices of both kinds** depends only on the product of the weights
almost everywhere. -/
theorem valueWith_weight (L : ℝ) :
    d.valueWith (weightMap W) L = c * d.valueWith (weightMap W') L := by
  rw [valueWith, valueWith, value, value, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => d.density_weight hW d.a Finset.univ u)

/-- **The anomaly of a graph with vertices of both kinds** depends only on the product of the
weights almost everywhere. -/
theorem anomalyWith_weight (L : ℝ) : d.anomalyWith (weightMap W) (weightDifferential W 0) L =
    c * d.anomalyWith (weightMap W') (weightDifferential W' 0) L := by
  have h1 (e : Fin (d.m+1)) : ∫ x in cube d.m L, d.upperWith (weightMap W) L e x =
      c * ∫ x in cube d.m L, d.upperWith (weightMap W') L e x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [upperWith, face, d.density_weight hW]
    ring
  have h2 : value (d.densityWith (weightDifferential W 0)) L =
      c * value (d.densityWith (weightDifferential W' 0)) L := by
    rw [value, value, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [densityWith, weightDifferential_zero]
    exact d.density_weight hW _ Finset.univ u
  simp only [anomalyWith, h1, h2, ← Finset.mul_sum]
  ring

end Graph.Defect.Intrinsic.Diagram

end HTProof

end

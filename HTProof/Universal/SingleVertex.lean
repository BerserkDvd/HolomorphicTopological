module

public import HTProof.Universal.GraphBoxAbsolute

/-!
# The graph with a single vertex

Layer U, for D2(c) and D3. The integral uses the same normalized
position measure and order of odd generators as the graphs with
edges. The integral of the differential vanishes by U1.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory

variable {H T : ℕ}

abbrev TestForm (n H T : ℕ) := Form (Fin n → Space H T) (PosDir n H T)

def pointGraph : Graph 1 0 := ⟨Fin.elim0,Fin.elim0,fun i => i.elim0⟩

theorem point_connected : pointGraph.Connected := by
  intro i j
  rw [Subsingleton.elim i j]

def vertexDensity (a : TestForm 1 H T) (x : Fin 1 → Space H T) : ℂ :=
  Grassmann.coeff ∅ (fibreMap 1 0 H T (posEmbed (a x)))

def vertexIntegral (a : TestForm 1 H T) : ℂ := ∫ x, vertexDensity a x

theorem vertex_integrable {a : TestForm 1 H T} (ha : IsTestData a) :
    Integrable (vertexDensity a) := by
  have h := pointGraph.fibre_absolute (k := 0) Fin.elim0
    (Grassmann.coeff ∅ ∘ₗ fibreMap 1 0 H T) point_connected ha
    (t := 0) (fun i => i.elim0)
  unfold vertexDensity
  simpa [Graph.boxIntegrand,Graph.testForm] using h

theorem vertexIntegral_eq (a : TestForm 1 H T) :
    vertexIntegral a = Grassmann.coeff ∅ (pointGraph.wD a (k := 0) Fin.elim0 0) := by
  rw [pointGraph.wD_eq_wA,Graph.coeff_wA_eq_integral]
  simp [vertexIntegral,vertexDensity,Graph.zFactor,Graph.anchoredForm,Form.ofFun,planeWave]

theorem vertexIntegral_d {a : TestForm 1 H T} (ha : IsTestData a) :
    vertexIntegral (Form.d (posFrame 1 H T) a) = 0 := by
  rw [vertexIntegral_eq]
  have h := pointGraph.d_wD point_connected ha (k := 0) Fin.elim0 (t₀ := 0) (fun i => i.elim0)
  have hz : Form.d (timeFrame 0) (pointGraph.wD a (k := 0) Fin.elim0) 0 = 0 := by
    simp [Form.d,Form.dOn]
  rw [hz,eq_comm,smul_eq_zero] at h
  rw [h.resolve_left (by exact pow_ne_zero _ (by norm_num)),map_zero]

end HTProof
end

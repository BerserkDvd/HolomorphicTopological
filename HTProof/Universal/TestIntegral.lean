module

public import HTProof.Universal.SingleVertex
public import HTProof.Universal.GraphInsertionTheorem

/-!
# Regulated and limiting integrals for a connected graph

Layer U, for D2 and D3. The isolated vertex has no boundary and
contributes at every scale. For graphs with edges the two limits
use U8. The defect is defined by the upper boundary and the
differential, before applying Stokes.
-/

@[expose] public section
noncomputable section

namespace HTProof

open MeasureTheory Filter Topology

/-- The integrals of the expansion: a single vertex, or a connected graph with edges, a test form
and a word in the shifts of the edges. -/
inductive TestIntegral (H T : ℕ)
  | vertex (a : TestForm 1 H T) (test : IsTestData a)
  | edges {n m k : ℕ} (G : Graph (n+1) (m+1)) (connected : G.Connected)
      (a : TestForm (n+1) H T) (test : IsTestData a) (q : Fin k → Fin (m+1) × Fin H)

namespace TestIntegral

variable {H T : ℕ} (D : TestIntegral H T)

/-- Absolute convergence, for a graph jointly in the positions and the times in `[ε, L]`. -/
def absolute (ε L : ℝ) : TestIntegral H T → Prop
  | vertex a _ => Integrable (vertexDensity a)
  | edges G _ a _ q => ∀ l, IntegrableOn (G.boxIntegrand a q l)
      (Set.univ ×ˢ timeBox _ ε L) (volume.prod volume)

theorem integrable {ε : ℝ} (hε : 0 < ε) (L : ℝ) : D.absolute ε L := by
  cases D with
  | vertex _ ha => exact vertex_integrable ha
  | edges G hg _ ha q => exact fun l => G.box_absolute q l hg ha hε L

/-- The regulated integral, with the times in `[ε, L]`. -/
def regulated (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => vertexIntegral a
  | edges G _ a _ q => G.WD a q ε L

/-- The integral at the scale `L`, with the times in `(0, L]`. -/
def effective (L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => vertexIntegral a
  | edges G _ a _ q => G.WL a q L

def bare : TestIntegral H T → ℂ
  | vertex a _ => vertexIntegral a
  | edges .. => 0

/-- The contribution of a graph to the regulated left side of the master equation, without the sign
`χ'` of `SPEC.md`: the faces where a time is `L`, and the differential of the test form. -/
def defect (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex a _ => -((-1 : ℂ)^(H+T) * vertexIntegral (Form.d (posFrame 1 H T) a))
  | @edges _ _ n _ _ G _ a _ q => (∑ e, G.boxFaceD a q ε L e L) -
      (-1 : ℂ)^((H+T)*(n+1)) * G.WD (Form.d (posFrame _ H T) a) q ε L

def lower (ε L : ℝ) : TestIntegral H T → ℂ
  | vertex .. => 0
  | edges G _ a _ q => ∑ e, G.boxFaceD a q ε L e ε

def insertion (L : ℝ) : TestIntegral H T → ℂ
  | vertex .. => 0
  | edges G _ a ha q => G.wholeTerm a q + ∑ C ∈ G.properLamanSets H T,
      (G.contract C).insertionAmplitude (G.insertion C ha q (G.insertionSign C (H+T))) L

def diagonal : TestIntegral H T → ℂ
  | vertex .. => 0
  | edges G _ a _ q => G.wholeTerm a q

theorem stokes {ε L : ℝ} (hε : 0 < ε) (hL : ε ≤ L) :
    D.defect ε L = D.lower ε L := by
  cases D with
  | vertex _ ha => simp [defect,lower,vertexIntegral_d ha]
  | edges G hg _ ha q =>
    rw [defect,lower,← G.u8c_word hg ha q hε hL,sub_sub_cancel]

variable (hd : 0 < H+T)
include hd

theorem cutoff {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => D.regulated ε L) (𝓝[>] 0) (𝓝 (D.effective L)) := by
  cases D with
  | vertex _ _ => exact tendsto_const_nhds
  | edges G hg _ ha q => exact G.tendsto_WD hg hd ha q hL

theorem small_bound {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ Λ →
      ‖D.effective L - D.bare‖ ≤ C * Real.sqrt L := by
  cases D with
  | vertex _ _ => exact ⟨0,le_rfl,by simp [effective,bare]⟩
  | edges G hg _ ha q => simpa only [effective,bare,sub_zero] using G.exists_norm_WL_le hg hd ha q hΛ

theorem small : Tendsto (fun L => D.effective L) (𝓝[>] 0) (𝓝 D.bare) := by
  cases D with
  | vertex _ _ => exact tendsto_const_nhds
  | edges G hg _ ha q => exact G.u8b hg hd ha q

theorem ward {L : ℝ} (hL : 0 < L) :
    Tendsto (fun ε => D.defect ε L) (𝓝[>] 0) (𝓝 (D.insertion L)) := by
  have h : Tendsto (fun ε => D.lower ε L) (𝓝[>] 0) (𝓝 (D.insertion L)) := by
    cases D with
    | vertex _ _ => exact tendsto_const_nhds
    | edges G hg _ ha q => exact G.u8d hg hd ha q hL
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hL] with ε hε
  exact (D.stokes hε.1 hε.2).symm

theorem ward_small : Tendsto (fun L => D.insertion L) (𝓝[>] 0) (𝓝 D.diagonal) := by
  cases D with
  | vertex _ _ => exact tendsto_const_nhds
  | edges G hg _ ha q =>
    refine (G.tendsto_wholeTerm hg hd ha q).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L hL
    exact (G.lowerFlux_eq hg hd ha q hL).trans (G.ward_insertion hg hd ha q hL)

end TestIntegral
end HTProof
end

module

public import HTProof.Universal.DefectLimits

/-!
# Convergence of integrals over the positions and then over the times

Layer U, for statement U8(a), (b) of `SPEC.md`, section 7. Let `F` be a function of the positions of
the vertices and of the times of the edges. One integrates first over the positions, at fixed
positive times (`integratePos`), and then over the times in `(0, L]` (`value`). With a cutoff
`ε > 0` the times run over `[ε, L]` (`regulated`).

`Converges F` says that `F` is absolutely integrable over the positions and the times in compact
sets of positive times, and that its integral over the positions has a bound which is integrable up
to the times zero. Then the integral over the times converges absolutely (`Converges.absolute`), and
it is the limit of the integrals with a cutoff (`Converges.limit`). For `L ≤ 1` it is at most a
multiple of `√L` (`Converges.error`), so it tends to zero with the scale `L` (`Converges.small`).
The order of the integrations matters: absolute integrability in the positions and times together is
only assumed for compact sets of positive times.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology

variable {m : ℕ} {E : Type} [MeasureSpace E]

/-- The integral of `F` over the positions, at the times `u`. -/
def integratePos (F : E × Times (m+1) → ℂ) (u : Times (m+1)) : ℂ :=
  ∫ z, F (z,u)

/-- The integral of `F` over the positions and then over the times in `(0, L]`. -/
def value (F : E × Times (m+1) → ℂ) (L : ℝ) : ℂ :=
  ∫ u in cube (m+1) L, integratePos F u

/-- The integral of `F` over the positions and then over the times in `[ε, L]`. -/
def regulated (F : E × Times (m+1) → ℂ) (L ε : ℝ) : ℂ :=
  ∫ u in Set.Icc (fun _ => ε) (fun _ => L), integratePos F u

/-- The conditions for the convergence of the integral of `F`, first over the positions and then
over the times. -/
structure Converges (F : E × Times (m+1) → ℂ) : Prop where
  /-- Absolute integrability in the positions and the times in a compact set of positive times. -/
  box : ∀ {S : Set (Times (m+1))}, IsCompact S → S ⊆ posTimes (m+1) →
    IntegrableOn F (Set.univ ×ˢ S) (volume.prod volume)
  /-- Absolute integrability in the positions at fixed positive times. -/
  fibre : ∀ {u}, u ∈ posTimes (m+1) → Integrable (fun z => F (z,u)) volume
  /-- The integral over the positions is continuous at positive times, and it has a bound which is
  integrable up to the times zero (`Majorized`), at every scale `L`. -/
  bound : ∀ {L : ℝ}, 0 < L → Majorized (fun u => integratePos F (L • u))

variable {F G : E × Times (m+1) → ℂ}

/-- The bound `Majorized` depends only on the values at positive times. -/
theorem Majorized.congr {f g : Times (m+1) → ℂ} (hf : Majorized f)
    (he : ∀ u ∈ posTimes (m+1), f u = g u) : Majorized g := by
  obtain ⟨hc,C,hc',h⟩ := hf
  refine ⟨fun u hu => (hc u hu).congr (Filter.eventuallyEq_of_mem
    (isOpen_posTimes.mem_nhds hu) (fun v hv => he v hv)), C,hc',fun u hu i => ?_⟩
  rw [← he u (fun j => (hu j (Set.mem_univ _)).1)]
  exact h u hu i

/-- The convergence depends only on the values at positive times. -/
theorem Converges.congr (hf : Converges F)
    (he : ∀ z u, u ∈ posTimes (m+1) → F (z,u) = G (z,u)) : Converges G where
  box := by
    intro S hs hp
    refine (hf.box hs hp).congr ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hs.measurableSet)] with z hz
    exact he _ _ (hp hz.2)
  fibre hu := (hf.fibre hu).congr (.of_forall fun z => he z _ hu)
  bound hL := (hf.bound hL).congr fun u hu =>
    integral_congr_ae (.of_forall fun z => he z _ (fun i => mul_pos hL (hu i)))

/-- The integral of the function zero converges. -/
theorem Converges.zero : Converges (fun _ : E × Times (m+1) => (0 : ℂ)) where
  box _ _ := integrable_zero _ _ _
  fibre _ := integrable_zero _ _ _
  bound _ := ⟨fun _ _ => continuousAt_const,0,le_rfl,fun _ _ _ => by simp [integratePos]⟩

/-- Convergence passes to multiples. -/
theorem Converges.mul (hf : Converges F) (c : ℂ) :
    Converges (fun z => c * F z) where
  box hs hp := (hf.box hs hp).const_mul c
  fibre hu := (hf.fibre hu).const_mul c
  bound hL := ((hf.bound hL).const_mul c).congr fun _ _ => (integral_const_mul _ _).symm

/-- Convergence passes to finite sums. -/
theorem Converges.sum {ι : Type} [Fintype ι] {u : ι → E × Times (m+1) → ℂ}
    (hu : ∀ i, Converges (u i)) : Converges (fun z => ∑ i, u i z) where
  box hs hp := integrable_finsetSum _ fun i _ => (hu i).box hs hp
  fibre hv := integrable_finsetSum _ fun i _ => (hu i).fibre hv
  bound hL := (Majorized.sum (fun i => (hu i).bound hL)).congr fun _ hv =>
    (integral_finsetSum _ fun i _ => (hu i).fibre (fun j => mul_pos hL (hv j))).symm

/-- After the integration over the positions the integral over the times in `(0, L]` converges
absolutely. -/
theorem Converges.absolute (hf : Converges F) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (integratePos F) (cube (m+1) L) volume :=
  integrable hL (hf.bound hL)

/-- **The cutoff can be removed**: the integral with the times in `[ε, L]` tends to that with the
times in `(0, L]`. -/
theorem Converges.limit (hf : Converges F) {L : ℝ} (hL : 0 < L) :
    Tendsto (regulated F L) (𝓝[>] 0) (𝓝 (value F L)) :=
  cutoff (f := integratePos F) hL (hf.bound hL)

/-- The integral at a scale `L ≤ 1` is at most a multiple of `√L`. -/
theorem Converges.error (hf : Converges F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 → ‖value F L‖ ≤ C * Real.sqrt L := by
  have h := hf.bound one_pos
  simp only [one_smul] at h
  exact h.small

/-- **The integral tends to zero with the scale `L`.** -/
theorem Converges.small (hf : Converges F) : Tendsto (value F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hf.error
  have hc : Tendsto (fun L => C * Real.sqrt L) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.mul_def] using! ((continuous_const.mul Real.continuous_sqrt :
      Continuous (fun L => C * Real.sqrt L)).continuousWithinAt
        (x := 0) (s := Set.Ioi (0 : ℝ))).tendsto
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with L hL
  exact h L hL.1 hL.2

end HTProof.Graph.Defect
end

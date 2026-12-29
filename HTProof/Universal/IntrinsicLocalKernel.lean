module

public import HTProof.Universal.DefectLocalKernel
public import HTProof.Universal.IntrinsicLocalization
public import HTProof.Universal.IntrinsicSlots

/-!
# The integral over the positions for small times at fixed ratios

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `G` be a graph in the tangential directions with `m + 1` edges, and `B` a graph in the normal
directions whose edges are some of those of `G`, the bulk edges. The integral `joint` of
`IntrinsicJoint.lean` contains their propagators and a function `f` of all positions. Let both
graphs be connected. Suppose that the numbers of vertices and edges satisfy the equation `Balanced`,
which for a graph with a defect means `τ(Γ) = 0`, and that at most `m` time differentials occur.
Then the integral at the Schwinger times `L u`, multiplied by the Jacobian `L^m` of a face,
converges for `L → 0` (`joint_limit`).

The limit `jointSymbol` is a finite sum. The one-form of an edge in one direction contributes a
differential of the positions or a `dt`, and the sum is over the sets of the pairs of an edge and a
direction which contribute a `dt` (`joint_slots`). In each term with a nonzero constant the powers
of `L` cancel, and the remaining integrals converge by `IntrinsicLocalization.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n p m b h t r s k l : ℕ}
variable (G : Graph (n+1) (m+1)) (B : Graph (p+1) b) (j : Fin b ↪ Fin (m+1))
  (I : Finset (PosDir (n+1) h t)) (J : Finset (PosDir p r s))
  (K : Finset (Fin (m+1))) (U : Finset (Fin b)) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin b × Fin r)

/-- The limit of the rescaled integral at the times `u`. The sum is over the sets `D` and `F` of
pairs of an edge and a direction whose one-forms contribute a `dt`, in the tangential and in the
normal directions. A term is the product of their numerical factors, of the integral `jointJet` over
the defect of derivatives of `f`, and of Gaussian moments in the topological directions. The
matrices `C` and `E` are those of `Graph.IsResponse` for the two graphs. -/
def jointSymbol (f : JointSpace (n+1) p h t r s → ℂ) (u : Times (m+1))
    (C : Fin (m+1) → Fin n → ℂ) (E : Fin b → Fin p → ℂ) :=
  ∑ D, ∑ F, (slotFactor G.lift I K k D u * slotFactor B J U l F (u ∘ j)) *
    (jointJet C E (slotWord F w) _ (slotWord D q) f *
      G.sMoment h (realPart D) u * B.sMoment r (realPart F) (u ∘ j))

variable {G B} {v : Fin (n+1)} {f : JointSpace (n+1) p h t r s → ℂ}
  (hg : G.Connected) (hb : B.Connected) {u : Times (m+1)} (hu : ∀ i, 0 < u i)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hb hu hf

/-- The integral `joint` as a finite sum of the integrals `moment`, over the sets of the one-forms
which contribute a `dt`. -/
theorem joint_slots :
    joint G.lift B j I J K U q w f u =
      ∑ D, ∑ F, (slotFactor G.lift I K k D u * slotFactor B J U l F (u ∘ j)) *
        moment G.lift B j (slotWord D q) (slotWord F w) (realPart D) (realPart F) f u := by
  let W := fun D F => slotFactor G.lift I K k D u * slotFactor B J U l F (u ∘ j)
  have hi D F := (fibre j hg hb hu hf (realPart D) (realPart F)
    (slotWord D q) (slotWord F w)).const_mul (W D F)
  unfold joint moment
  simp only [← integral_const_mul]
  conv_rhs => arg 2; ext D; rw [← integral_finsetSum _ fun F _ => hi D F]
  rw [← integral_finsetSum _ fun D _ => integrable_finsetSum _ fun F _ => hi D F]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [jointIntegrand,scalar_slots _ _ _ _ hu,scalar_slots _ _ _ _ (u := u ∘ j) (fun i => hu _)]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ => ?_
  refine Finset.sum_congr rfl fun F _ => ?_
  unfold integrandMoment W
  ring

variable {C : Fin (m+1) → Fin n → ℂ} {E : Fin b → Fin p → ℂ}
  (hl : Balanced n p m b h t r s) (hk : K.card + U.card ≤ m)
  (hG : G.IsResponse u C) (hB : B.IsResponse (u ∘ j) E)
include hl hk hG hB

/-- The limit of `joint_limit`, if the scale `L` is written as `a²`. -/
theorem joint_limit_sq :
    Tendsto (fun a : ℝ => (a ^ 2) ^ m • joint G.lift B j I J K U q w f (a ^ 2 • u))
      (𝓝[>] 0) (𝓝 (jointSymbol G B j I J K U q w f u C E)) := by
  refine Tendsto.congr' (f₁ := fun a : ℝ => ∑ D, ∑ F, (a ^ 2) ^ m •
    ((slotFactor G.lift I K k D (a ^ 2 • u) * slotFactor B J U l F ((a ^ 2 • u) ∘ j)) *
      moment G.lift B j (slotWord D q) (slotWord F w) (realPart D) (realPart F) f (a ^ 2 • u)))
      (eventually_nhdsWithin_of_forall fun a ha => ?_) ?_
  · have hp : ∀ i, 0 < (a ^ 2 • u) i := fun i => mul_pos (pow_pos ha _) (hu i)
    simp only [joint_slots j I J K U q w hg hb hp hf,Finset.smul_sum]
  unfold jointSymbol
  refine tendsto_finsetSum _ fun D _ => tendsto_finsetSum _ fun F _ => ?_
  by_cases hd : G.lift.slotConst (testFunctional K I) D = 0
  · simp only [slotFactor,hd,zero_mul,mul_zero,smul_zero]
    exact tendsto_const_nhds
  by_cases he : B.slotConst (testFunctional U J) F = 0
  · simp only [slotFactor,he,zero_mul,mul_zero,smul_zero]
    exact tendsto_const_nhds
  obtain ⟨hcard,hd',he'⟩ := saturated hl hk hd he
  have hx := (moment_limit j hg hb hu hf (realPart D) (realPart F) hG hB
    (slotWord D q) (slotWord F w)).const_mul (slotFactor G.lift I K k D u * slotFactor B J U l F (u ∘ j))
  refine hx.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne'
  dsimp only
  rw [show (a ^ 2 • u) ∘ j = a ^ 2 • (u ∘ j) from rfl]
  unfold slotFactor
  rw [← scale_slots D rfl hd' u (show 0 < a from ha),← scale_slots F rfl he' (u ∘ j) (show 0 < a from ha)]
  simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_inv,Defect.dimension,
    ← hcard,pow_add]
  field_simp

/-- **The limit at fixed ratios of the times.** Let the two graphs be connected, let `Balanced`
hold, and let at most `m` time differentials occur. Then the integral over the positions at the
times `L u`, multiplied by `L^m`, converges to `jointSymbol` for `L → 0`. -/
theorem joint_limit :
    Tendsto (fun L : ℝ => L ^ m • joint G.lift B j I J K U q w f (L • u))
      (𝓝[>] 0) (𝓝 (jointSymbol G B j I J K U q w f u C E)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_nhdsWithin_of_forall fun x hx =>
      Real.sqrt_pos.mpr hx⟩
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ((joint_limit_sq j I J K U q w hg hb hu hf hl hk hG hB).comp hs).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [Function.comp_apply,Real.sq_sqrt (show 0 < L from hL).le]

end HTProof.Graph.Defect.Intrinsic
end

module

public import HTProof.Universal.DefectLocalization
public import HTProof.Universal.DefectSlots
public import HTProof.Universal.GraphCollisionSymbol

/-!
# The limit of the product of two kernels at fixed ratios of the times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The function `joint` of the
Schwinger times is the integral over the positions of a function `f` times the kernels of two
graphs, `G` along the defect and `B` in the normal directions.

The propagator of an edge is a Gaussian times a product of one-forms, one for each direction. Each
of them is the sum of a term with `dt_e` and a term with the differentials of the positions. A
*slot* is a pair of an edge and a direction. The terms of the expanded product are numbered by the
sets `D` of the slots in which the term with `dt_e` is taken.

* `scalar_slots`: the kernel of a graph is a sum over the sets `D` of slots. The term of `D` is a
  function `slotFactor` of the times alone, multiplied by a Gaussian with a polynomial factor
  (`kernel`).
* `joint_slots`: hence `joint` is a finite sum of Gaussian moments of `f` (`moment`), multiplied by
  functions of the times.
* `joint_limit`: let the numbers of vertices and edges satisfy `Balanced`, which is the equation
  `τ = 0`, and let at most `m` of the `m + 1` time differentials occur. Then `L^m` times `joint` at
  the times `L u` converges for `L → 0` to `jointSymbol`. This is a finite sum of integrals over the
  defect of holomorphic derivatives of `f`, multiplied by Gaussian moments of the two graphs.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {n p m h t r s k l : ℕ}

/-- The factor, as a function of the times, of the term of the kernel of a graph in which `dt_e` is
taken for the slots in `D`. A slot is a pair of an edge and a direction. The sign `(-1)^k` comes
from the `k` derivatives in the shifts. -/
def slotFactor (G : Graph (n+1) m) (I : Finset (PosDir n h t))
    (K : Finset (Fin m)) (k : ℕ) (D : Finset (Slot m h t)) (u : Times m) :=
  (-1 : ℂ)^k * (G.slotConst (testFunctional K I) D * slotWeight D u)

/-- At positive times the kernel of a graph is the sum over all sets `D` of slots of the factor
`slotFactor` times the Gaussian with a polynomial factor `kernel`. -/
theorem scalar_slots (G : Graph (n+1) m) (I : Finset (PosDir n h t))
    (K : Finset (Fin m)) (q : Fin k → Fin m × Fin h) {u : Times m} (hu : ∀ i, 0 < u i)
    (x : Positions n h t) :
    scalar G I K q u x = ∑ D, slotFactor G I K k D u *
      kernel G (slotWord D q) (realPart D) u x := by
  rw [scalar,G.apply_anchoredForm_eq_sum _ _ _ hu,Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have he := G.ysProd_eq_univ (yLabels D k) (Sum.elim id q) (realPart D) (x,u)
  change _ = G.ysProd Finset.univ (slotWord D q) (realPart D) (x,u) at he
  rw [kernel,← he,ysProd,yLabels,Finset.prod_disjSum,zFactor,Finset.prod_neg,
    Finset.card_univ,Fintype.card_fin]
  simp only [Sum.elim_inl,Sum.elim_inr,id_eq,slotFactor,slotWeight]
  ring

variable (G : Graph (n+1) (m+1)) (B : Graph (p+1) (m+1))
  (I : Finset (PosDir (n+1) h t)) (J : Finset (PosDir p r s))
  (K U : Finset (Fin (m+1))) (q : Fin k → Fin (m+1) × Fin h) (w : Fin l → Fin (m+1) × Fin r)

/-- The limit in `joint_limit`, as a sum over the sets of slots of the two graphs. Each term is the
product of the two factors `slotFactor`, the integral `jointJet` over the defect of holomorphic
derivatives of `f`, and the two Gaussian moments. The matrices `C` and `E` are those of
`Graph.IsResponse` for the two graphs. -/
def jointSymbol (f : JointSpace (n+1) p h t r s → ℂ) (u : Times (m+1))
    (C : Fin (m+1) → Fin n → ℂ) (E : Fin (m+1) → Fin p → ℂ) :=
  ∑ D, ∑ F, (slotFactor G.lift I K k D u * slotFactor B J U l F u) *
    (jointJet C E (slotWord F w) _ (slotWord D q) f *
      G.sMoment h (realPart D) u * B.sMoment r (realPart F) u)

variable {G B} {v : Fin (n+1)} {f : JointSpace (n+1) p h t r s → ℂ}
  (hg : G.Connected) (hb : B.Connected) {u : Times (m+1)} (hu : ∀ i, 0 < u i)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)

include hg hb hu hf

/-- The integral over the positions as a finite sum of Gaussian moments of `f`. -/
theorem joint_slots :
    joint G.lift B I J K U q w f u =
      ∑ D, ∑ F, (slotFactor G.lift I K k D u * slotFactor B J U l F u) *
        moment G.lift B (slotWord D q) (slotWord F w) (realPart D) (realPart F) f u := by
  let W := fun D F => slotFactor G.lift I K k D u * slotFactor B J U l F u
  have hi D F := (fibre hg hb hu hf (realPart D) (realPart F)
    (slotWord D q) (slotWord F w)).const_mul (W D F)
  unfold joint moment
  simp only [← integral_const_mul]
  conv_rhs => arg 2; ext D; rw [← integral_finsetSum _ fun F _ => hi D F]
  rw [← integral_finsetSum _ fun D _ => integrable_finsetSum _ fun F _ => hi D F]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [jointIntegrand,scalar_slots _ _ _ _ hu,scalar_slots _ _ _ _ hu]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ => ?_
  refine Finset.sum_congr rfl fun F _ => ?_
  unfold integrandMoment W
  ring

variable {C : Fin (m+1) → Fin n → ℂ} {E : Fin (m+1) → Fin p → ℂ}
  (hl : Balanced n p m h t r s) (hk : K.card + U.card ≤ m)
  (hG : G.IsResponse u C) (hB : B.IsResponse u E)
include hl hk hG hB

/-- The statement of `joint_limit` for `L = a²` and `a → 0`. -/
theorem joint_limit_sq :
    Tendsto (fun a : ℝ => (a ^ 2) ^ m • joint G.lift B I J K U q w f (a ^ 2 • u))
      (𝓝[>] 0) (𝓝 (jointSymbol G B I J K U q w f u C E)) := by
  refine Tendsto.congr' (f₁ := fun a : ℝ => ∑ D, ∑ F, (a ^ 2) ^ m •
    ((slotFactor G.lift I K k D (a ^ 2 • u) * slotFactor B J U l F (a ^ 2 • u)) *
      moment G.lift B (slotWord D q) (slotWord F w) (realPart D) (realPart F) f (a ^ 2 • u)))
      (eventually_nhdsWithin_of_forall fun a ha => ?_) ?_
  · have hp : ∀ i, 0 < (a ^ 2 • u) i := fun i => mul_pos (pow_pos ha _) (hu i)
    simp only [joint_slots I J K U q w hg hb hp hf,Finset.smul_sum]
  unfold jointSymbol
  refine tendsto_finsetSum _ fun D _ => tendsto_finsetSum _ fun F _ => ?_
  by_cases hd : G.lift.slotConst (testFunctional K I) D = 0
  · simp only [slotFactor,hd,zero_mul,mul_zero,smul_zero]
    exact tendsto_const_nhds
  by_cases he : B.slotConst (testFunctional U J) F = 0
  · simp only [slotFactor,he,zero_mul,mul_zero,smul_zero]
    exact tendsto_const_nhds
  obtain ⟨hcard,hd',he'⟩ := saturated hl hk hd he
  have hx := (moment_limit hg hb hu hf (realPart D) (realPart F) hG hB
    (slotWord D q) (slotWord F w)).const_mul (slotFactor G.lift I K k D u * slotFactor B J U l F u)
  refine hx.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne'
  unfold slotFactor
  rw [← scale_slots D rfl hd' u (show 0 < a from ha),← scale_slots F rfl he' u (show 0 < a from ha)]
  simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_inv,dimension,
    ← hcard,pow_add]
  field_simp

/-- **The limit at fixed ratios `u` of the times.** For `L → 0` the integral over the positions at
the times `L u`, times `L^m`, converges to `jointSymbol`. Here the numbers of vertices and edges
satisfy `Balanced`, and at least one of the `m + 1` time differentials is missing in the two
kernels. -/
theorem joint_limit :
    Tendsto (fun L : ℝ => L ^ m • joint G.lift B I J K U q w f (L • u))
      (𝓝[>] 0) (𝓝 (jointSymbol G B I J K U q w f u C E)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_nhdsWithin_of_forall fun x hx =>
      Real.sqrt_pos.mpr hx⟩
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ((joint_limit_sq I J K U q w hg hb hu hf hl hk hG hB).comp hs).congr'
    (eventually_nhdsWithin_of_forall fun L hL => ?_)
  simp only [Function.comp_apply,Real.sq_sqrt (show 0 < L from hL).le]

end HTProof.Graph.Defect
end

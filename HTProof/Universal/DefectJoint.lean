module

public import HTProof.Universal.DefectKernel
public import HTProof.Universal.DefectMeasures
public import HTProof.Analysis.GaussProduct

/-!
# Integrals over the positions at fixed times

Layer U, for statement U8(a,b) of `SPEC.md` with a defect (section 7). The function `f` depends on
the positions of `n` points along the defect and on the normal positions of `p` points
(`JointSpace`). It is multiplied by two kernels at the same Schwinger times, that of a graph `G`
along the defect and that of a graph `B` in the normal directions (`jointIntegrand`). The integral
over all positions is the function `joint` of the times.

The decay of `f` is described by an auxiliary graph `A` with fixed times `τ`: all derivatives of `f`
are bounded by multiples of the Gaussian `envelope A τ`. Let `B` be connected, and let `G` be
connected if the edges of `A` are added.

* `joint_bound`: for times in a compact set of positive times the integrand is bounded by one
  integrable function of the positions.
* `joint_absolute`: so it is integrable in the positions and such times together.
* `joint_continuous`: the integral over the positions is continuous at positive times.
* `joint_iterated`: one can integrate over the normal positions first.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology

variable {n p m h t r s k l a : ℕ}
  {G : Graph (n+1) m} {B : Graph (p+1) m}

/-- The Gaussian `exp(-∑ |x_e|²/τ_e)` with a sum over the edges `e` of the graph `A`, where `x_e` is
the difference of the positions along `e`, with the last vertex at zero. -/
def envelope (A : Graph (n+1) a) (τ : Times a) (x : Positions n h t) :=
  Real.exp (-A.quad x τ)

/-- The Gaussian is positive and at most one. -/
theorem envelope_mem (A : Graph (n+1) a) {τ : Times a} (hτ : ∀ i, 0 < τ i)
    (x : Positions n h t) : envelope A τ x ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (A.quad_nonneg x hτ))⟩

/-- The kernel of a graph is continuous in the positions and in the times, at positive times. -/
theorem scalar_continuous (I : Finset (PosDir n h t)) (K : Finset (Fin m))
    (q : Fin k → Fin m × Fin h) {u : Times m} (hu : u ∈ posTimes m) (x : Positions n h t) :
    ContinuousAt (fun p : GraphSpace n m h t => scalar G I K q p.2 p.1) (x,u) := by
  have ha : ContinuousAt (G.anchoredWeight (T := t) 0 (0 : Fin m → Fin h → ℂ)) (x,u) := by
    simp_rw [show G.anchoredWeight (T := t) 0 (0 : Fin m → Fin h → ℂ) =
      fun p => ((Real.pi ^ (-(t : ℝ)/2) : ℝ) : ℂ)^m *
        Complex.exp (G.anchoredExponent 0 0 p) from funext (G.anchoredWeight_eq 0 0)]
    exact continuousAt_const.mul
      (((G.poly1_anchoredExponent _ _).1 x u hu).continuousAt.cexp)
  have hb := ((G.polyCoeff_anchoredForms (H := h) (T := t)).linear_apply
    (testFunctional K I)).1 x u hu
  simp only [scalar,Graph.anchoredForm_eq_smul,map_smul,smul_eq_mul]
  exact ((G.poly1_zFactor q).1 x u hu).continuousAt.mul (ha.mul hb.continuousAt)

/-- The Gaussian of `A` times the kernel of `G` has a Gaussian bound in the positions, uniformly for
times in a compact set of positive times. -/
theorem envelope_gauss (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Times a} (hτ : ∀ i, 0 < τ i)
    (I : Finset (PosDir n h t)) (K : Finset (Fin m)) (q : Fin k → Fin m × Fin h)
    {S : Set (Times m)} (hs : IsCompact S) (hp : S ⊆ posTimes m) :
    GaussOn S (fun z : GraphSpace n m h t => envelope A τ z.1 * ‖scalar G I K q z.2 z.1‖) := by
  obtain ⟨_,M,_,hm,hbox⟩ := exists_box hs hp
  obtain ⟨c,hc,he⟩ := G.exists_gauss_append_le (H := h) (T := t) A hg hτ hm
  have ha : GaussOn S (fun p : GraphSpace n m h t =>
      envelope A τ p.1 * ‖G.anchoredWeight 0 0 p‖) := by
    refine ⟨0,c,(Real.pi ^ (-(t : ℝ)/2))^m,hc,fun x u hu => ?_⟩
    dsimp only [envelope]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      G.norm_anchoredWeight_zero x (hp hu),zero_mul,zero_sub,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he u (fun e => ⟨hp hu e,(hbox u hu e).2⟩) x)
      (pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) _)
  have hb := ((G.poly1_zFactor (T := t) q).mul
    ((G.polyCoeff_anchoredForms (H := h) (T := t)).linear_apply
      (testFunctional K I))).2 S hs hp
  refine ha.of_norm_le_mul hb.1 fun x u _ => le_of_eq ?_
  simp only [scalar,Graph.anchoredForm_eq_smul,map_smul,smul_eq_mul,norm_mul,
    Real.norm_of_nonneg (norm_nonneg _)]
  ring

variable (G : Graph (n+1) m) (B : Graph (p+1) m)
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s)) (K U : Finset (Fin m))
  (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r)

/-- The positions of `n` points along the defect `ℂ^h × ℝ^t` and of `p` points in the normal
directions `ℂ^r × ℝ^s`. -/
abbrev JointSpace (n p h t r s : ℕ) := Positions n h t × Positions p r s

/-- The function `f` times the kernel of `B` in the normal positions and the kernel of `G` in the
positions along the defect, at the same times. -/
def jointIntegrand (f : JointSpace n p h t r s → ℂ)
    (z : JointSpace n p h t r s × Times m) : ℂ :=
  f z.1 * scalar B J U w z.2 z.1.2 * scalar G I K q z.2 z.1.1

/-- The integral of `jointIntegrand` over all positions, as a function of the times. -/
def joint (f : JointSpace n p h t r s → ℂ) (u : Times m) : ℂ :=
  ∫ z, jointIntegrand G B I J K U q w f (z,u)

variable {G B} (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {f : JointSpace n p h t r s → ℂ}
  (hf : Enveloped (fun z => envelope A τ z.1) f)

include hf in
/-- The integrand is continuous in the positions and in the times, at positive times. -/
theorem joint_cont {u : Times m} (hu : u ∈ posTimes m) (z : JointSpace n p h t r s) :
    ContinuousAt (jointIntegrand G B I J K U q w f) (z,u) := by
  exact (hf.1.continuous.continuousAt.comp (x := (z,u)) continuousAt_fst |>.mul
    ((scalar_continuous (G := B) J U w hu z.2).comp
      (x := (z,u)) (f := fun p : JointSpace n p h t r s × Times m => (p.1.2,p.2)) (by fun_prop))).mul
    ((scalar_continuous (G := G) I K q hu z.1).comp
      (x := (z,u)) (f := fun p : JointSpace n p h t r s × Times m => (p.1.1,p.2)) (by fun_prop))

include hg hb hτ hf

/-- For times in a compact set of positive times the integrand is bounded by one integrable function
of the positions. -/
theorem joint_bound {S : Set (Times m)} (hs : IsCompact S) (hp : S ⊆ posTimes m) :
    ∃ b : JointSpace n p h t r s → ℝ, Integrable b volume ∧
    ∀ z, ∀ u ∈ S, ‖jointIntegrand G B I J K U q w f (z,u)‖ ≤ b z := by
  obtain ⟨D,c,C,hc,h⟩ := envelope_gauss A hg hτ I K q hs hp
  obtain ⟨E,d,F,hd,h'⟩ := ((scalar_gauss hb J U w).2 S hs hp).1
  obtain ⟨M,hm⟩ := hf.exists_norm_le
  refine ⟨_,(((integrable_exp_norm volume D hc).const_mul C).mul_prod
    ((integrable_exp_norm volume E hd).const_mul F)).const_mul |M|,?_⟩
  rintro ⟨x,y⟩ u hu
  have hp' := (envelope_mem A hτ x).1.le
  have h1 := h x u hu
  rw [Real.norm_of_nonneg (mul_nonneg hp' (norm_nonneg _))] at h1
  have h2 := h' y u hu
  have h3 : ‖f (x,y)‖ ≤ |M| * envelope A τ x :=
    (hm (x,y)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp')
  simp only [jointIntegrand,norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc,mul_comm ‖scalar B J U w u y‖,← mul_assoc (envelope A τ x)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (norm_nonneg _) ((mul_nonneg hp' (norm_nonneg _)).trans h1))
    (abs_nonneg _)

/-- The integrand is integrable in the positions and in the times of a compact set of positive
times. -/
theorem joint_absolute {S : Set (Times m)} (hs : IsCompact S) (hp : S ⊆ posTimes m) :
    IntegrableOn (jointIntegrand G B I J K U q w f) (Set.univ ×ˢ S) (volume.prod volume) := by
  obtain ⟨b,hi,hbound⟩ := joint_bound I J K U q w A hg hb hτ hf hs hp
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) S volume :=
    continuousOn_const.integrableOn_compact hs
  have h2 := hi.mul_prod h1
  rw [← (Measure.restrict_univ : (volume : Measure (JointSpace n p h t r s)).restrict
    Set.univ = volume),
    Measure.prod_restrict (μ := (volume : Measure (JointSpace n p h t r s))) (ν := (volume : Measure (Times m)))] at h2
  have hc : ContinuousOn (jointIntegrand G B I J K U q w f) (Set.univ ×ˢ S) :=
    fun z hz => (joint_cont I J K U q w A hf (hp hz.2) z.1).continuousWithinAt
  have hm : MeasurableSet ((Set.univ : Set (JointSpace n p h t r s)) ×ˢ S) :=
    MeasurableSet.univ.prod hs.measurableSet
  refine h2.mono' (hc.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  simpa only [mul_one] using hbound z.1 z.2 hz.2

/-- At positive times the integrand is integrable in the positions. -/
theorem joint_fibre {u : Times m} (hu : u ∈ posTimes m) :
    Integrable (fun z => jointIntegrand G B I J K U q w f (z,u)) volume := by
  obtain ⟨b,hi,h⟩ := joint_bound I J K U q w A hg hb hτ hf isCompact_singleton
    (Set.singleton_subset_iff.mpr hu)
  have hc : Continuous fun z => jointIntegrand G B I J K U q w f (z,u) :=
    continuous_iff_continuousAt.mpr fun z => (joint_cont I J K U q w A hf hu z).comp
      (f := fun z => (z,u)) (continuous_id.prodMk continuous_const).continuousAt
  exact hi.mono' hc.aestronglyMeasurable (.of_forall fun z => h z u rfl)

/-- The integral over the positions is continuous at positive times. -/
theorem joint_continuous {u : Times m} (hu : u ∈ posTimes m) :
    ContinuousAt (joint G B I J K U q w f) u := by
  obtain ⟨S,hs,hu',hp⟩ := exists_compact_subset isOpen_posTimes hu
  obtain ⟨b,hi,h⟩ := joint_bound I J K U q w A hg hb hτ hf hs hp
  refine continuousAt_of_dominated (F := fun v z => jointIntegrand G B I J K U q w f (z,v))
    ?_ ?_ hi (.of_forall fun z => ?_)
  · filter_upwards [mem_interior_iff_mem_nhds.mp hu'] with v hv
    exact (joint_fibre I J K U q w A hg hb hτ hf (hp hv)).aestronglyMeasurable
  · filter_upwards [mem_interior_iff_mem_nhds.mp hu'] with v hv
    exact .of_forall fun z => h z v hv
  · exact (joint_cont I J K U q w A hf hu z).comp (f := fun v => (z,v))
      (continuous_const.prodMk continuous_id).continuousAt

/-- The integral over the positions can be taken first over the normal positions and then along the
defect. -/
theorem joint_iterated {u : Times m} (hu : u ∈ posTimes m) :
    joint G B I J K U q w f u =
      ∫ x, (∫ y, f (x,y) * scalar B J U w u y) * scalar G I K q u x := by
  erw [joint,integral_prod _ (joint_fibre I J K U q w A hg hb hτ hf hu)]
  simp only [jointIntegrand,integral_mul_const]

end HTProof.Graph.Defect
end

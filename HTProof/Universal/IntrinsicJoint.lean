module

public import HTProof.Universal.DefectJoint

/-!
# The integral over the positions for a tangential and a normal graph

Layer U, for statement U8(a) of `SPEC.md` with a defect (section 7).

The integrand of a graph with bulk and defect edges is a finite sum of products. One factor belongs
to a graph `G` in the tangential directions, which has all edges, and the other one to a graph `B`
in the normal directions. The edges of `B` are the bulk edges, given by an embedding `j` into the
edges of `G`, and its Schwinger times are those of the bulk edges. Such a product is
`jointIntegrand`. It also contains a function `f` of all positions, which comes from the test form.
This function need not be a product, and only its decay in the tangential positions is used, given
by an auxiliary graph `A`.

* `joint_bound`: for times in a compact set of positive times the integrand is bounded by one
  integrable function of the positions.
* `joint_absolute`, `joint_fibre`: it is absolutely integrable over the positions and these times,
  and over the positions at each positive time.
* `joint_continuous`: the integral `joint` over the positions is continuous in the times, at
  positive times.
* `joint_iterated`: it can be computed by integrating first over the normal positions.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open MeasureTheory Filter Topology
variable {n p m b h t r s k l a : ℕ}
variable (G : Graph (n+1) m) (B : Graph (p+1) b) (j : Fin b ↪ Fin m)
  (I : Finset (PosDir n h t)) (J : Finset (PosDir p r s)) (K : Finset (Fin m)) (U : Finset (Fin b))
  (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)

/-- The function `f` of the positions times the coefficients of the propagators of `B` in the normal
positions, at the times `u ∘ j`, and of the propagators of `G` in the tangential positions, at the
times `u`. The sets `I` and `J` give the differentials of the test form along and normal to the
defect. The sets `K` and `U` give the time differentials from `G` and from `B`, and the words `q`
and `w` the derivatives in the tangential and in the normal shifts. -/
def jointIntegrand (f : JointSpace n p h t r s → ℂ)
    (z : JointSpace n p h t r s × Times m) : ℂ :=
  f z.1 * scalar B J U w (z.2 ∘ j) z.1.2 * scalar G I K q z.2 z.1.1

/-- The integral of `jointIntegrand` over all positions, at the times `u`. -/
def joint (f : JointSpace n p h t r s → ℂ) (u : Times m) : ℂ :=
  ∫ z, jointIntegrand G B j I J K U q w f (z,u)

variable {G B} (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ e, 0 < τ e) {f : JointSpace n p h t r s → ℂ}
  (hf : Enveloped (fun z => envelope A τ z.1) f)

include hf in
/-- The integrand is continuous in the positions and the times, at positive times. -/
theorem joint_cont {u : Times m} (hu : u ∈ posTimes m) (z : JointSpace n p h t r s) :
    ContinuousAt (jointIntegrand G B j I J K U q w f) (z,u) := by
  exact (hf.1.continuous.continuousAt.comp (x := (z,u)) continuousAt_fst |>.mul
    ((scalar_continuous (G := B) J U w (u := u ∘ j) (fun i => hu _) z.2).comp
      (x := (z,u)) (f := fun p : JointSpace n p h t r s × Times m => (p.1.2,fun i => p.2 (j i))) (by fun_prop))).mul
    ((scalar_continuous (G := G) I K q hu z.1).comp
      (x := (z,u)) (f := fun p : JointSpace n p h t r s × Times m => (p.1.1,p.2)) (by fun_prop))

include hg hb hτ hf

/-- **A dominating function.** Let `G` with the auxiliary edges `A` be connected, and `B` connected.
For times in a compact set of positive times the integrand is bounded by one integrable function of
the positions. -/
theorem joint_bound {S : Set (Times m)} (hs : IsCompact S) (hp : S ⊆ posTimes m) :
    ∃ b : JointSpace n p h t r s → ℝ, Integrable b volume ∧
    ∀ z, ∀ u ∈ S, ‖jointIntegrand G B j I J K U q w f (z,u)‖ ≤ b z := by
  obtain ⟨D,c,C,hc,h⟩ := envelope_gauss A hg hτ I K q hs hp
  have hj : Continuous (fun u : Times m => u ∘ j) :=
    continuous_pi fun i => continuous_apply (j i)
  obtain ⟨E,d,F,hd,h'⟩ := ((scalar_gauss hb J U w).2 _ (hs.image hj)
    (by rintro _ ⟨u,hu,rfl⟩ i; exact hp hu (j i))).1
  obtain ⟨M,hm⟩ := hf.exists_norm_le
  refine ⟨_,(((integrable_exp_norm volume D hc).const_mul C).mul_prod
    ((integrable_exp_norm volume E hd).const_mul F)).const_mul |M|,?_⟩
  rintro ⟨x,y⟩ u hu
  have hp' := (envelope_mem A hτ x).1.le
  have h1 := h x u hu
  rw [Real.norm_of_nonneg (mul_nonneg hp' (norm_nonneg _))] at h1
  have h2 := h' y (u ∘ j) ⟨u,hu,rfl⟩
  have h3 : ‖f (x,y)‖ ≤ |M| * envelope A τ x :=
    (hm (x,y)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp')
  simp only [jointIntegrand,norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc,mul_comm ‖scalar B J U w (u ∘ j) y‖,← mul_assoc (envelope A τ x)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (norm_nonneg _) ((mul_nonneg hp' (norm_nonneg _)).trans h1))
    (abs_nonneg _)

/-- The integrand is absolutely integrable over all positions and a compact set of positive
times. -/
theorem joint_absolute {S : Set (Times m)} (hs : IsCompact S) (hp : S ⊆ posTimes m) :
    IntegrableOn (jointIntegrand G B j I J K U q w f) (Set.univ ×ˢ S) (volume.prod volume) := by
  obtain ⟨b,hi,hbound⟩ := joint_bound j I J K U q w A hg hb hτ hf hs hp
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) S volume :=
    continuousOn_const.integrableOn_compact hs
  have h2 := hi.mul_prod h1
  rw [← (Measure.restrict_univ : (volume : Measure (JointSpace n p h t r s)).restrict
    Set.univ = volume),
    Measure.prod_restrict (μ := (volume : Measure (JointSpace n p h t r s))) (ν := (volume : Measure (Times m)))] at h2
  have hc : ContinuousOn (jointIntegrand G B j I J K U q w f) (Set.univ ×ˢ S) :=
    fun z hz => (joint_cont j I J K U q w A hf (hp hz.2) z.1).continuousWithinAt
  have hm : MeasurableSet ((Set.univ : Set (JointSpace n p h t r s)) ×ˢ S) :=
    MeasurableSet.univ.prod hs.measurableSet
  refine h2.mono' (hc.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  simpa only [mul_one] using hbound z.1 z.2 hz.2

/-- At positive times the integrand is absolutely integrable over the positions. -/
theorem joint_fibre {u : Times m} (hu : u ∈ posTimes m) :
    Integrable (fun z => jointIntegrand G B j I J K U q w f (z,u)) volume := by
  obtain ⟨b,hi,h⟩ := joint_bound j I J K U q w A hg hb hτ hf isCompact_singleton
    (Set.singleton_subset_iff.mpr hu)
  have hc : Continuous fun z => jointIntegrand G B j I J K U q w f (z,u) :=
    continuous_iff_continuousAt.mpr fun z => (joint_cont j I J K U q w A hf hu z).comp
      (f := fun z => (z,u)) (continuous_id.prodMk continuous_const).continuousAt
  exact hi.mono' hc.aestronglyMeasurable (.of_forall fun z => h z u rfl)

/-- The integral over the positions is continuous in the times, at positive times. -/
theorem joint_continuous {u : Times m} (hu : u ∈ posTimes m) :
    ContinuousAt (joint G B j I J K U q w f) u := by
  obtain ⟨S,hs,hu',hp⟩ := exists_compact_subset isOpen_posTimes hu
  obtain ⟨b,hi,h⟩ := joint_bound j I J K U q w A hg hb hτ hf hs hp
  refine continuousAt_of_dominated (F := fun v z => jointIntegrand G B j I J K U q w f (z,v))
    ?_ ?_ hi (.of_forall fun z => ?_)
  · filter_upwards [mem_interior_iff_mem_nhds.mp hu'] with v hv
    exact (joint_fibre j I J K U q w A hg hb hτ hf (hp hv)).aestronglyMeasurable
  · filter_upwards [mem_interior_iff_mem_nhds.mp hu'] with v hv
    exact .of_forall fun z => h z v hv
  · exact (joint_cont j I J K U q w A hf hu z).comp (f := fun v => (z,v))
      (continuous_const.prodMk continuous_id).continuousAt

/-- The integral over all positions as an integral over the normal positions, followed by one over
the tangential positions. -/
theorem joint_iterated {u : Times m} (hu : u ∈ posTimes m) :
    joint G B j I J K U q w f u =
      ∫ x, (∫ y, f (x,y) * scalar B J U w (u ∘ j) y) * scalar G I K q u x := by
  erw [joint,integral_prod _ (joint_fibre j I J K U q w A hg hb hτ hf hu)]
  simp only [jointIntegrand,integral_mul_const]

end HTProof.Graph.Defect.Intrinsic
end

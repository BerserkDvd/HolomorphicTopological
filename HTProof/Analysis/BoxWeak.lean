module

public import HTProof.Analysis.BoxTrace

/-!
# Limits of the integrals of densities over boxes

Layer A, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `f_r`, for `r → 0`, be
functions on the cube `(0, L]^ι` with a common integrable bound. `Weak L f` says that their
integrals over the boxes away from zero converge. No pointwise limit is assumed.

* Then the integrals over all boxes in the cube converge (`Weak.converges`). The limit over the
  whole cube is the limit for `c → 0` of the limits over the cubes `(c, L]^ι` (`Weak.trim`).
* Let the `w_r` be densities on the face where exactly the coordinates in `S` are zero, with the
  property `Weak L w`, and let `weakMass S w` be the limit of their masses. It is an additive
  function of the boxes (`Weak.splits`), and its trace at a box is its value there if the zeros of
  the box are `S`, and zero if not (`Weak.shrink_limit`).
* **An additive function is determined by its traces** (`eq_of_weak`): if at every box the trace of
  `F` is the limit mass for the set of its zeros, `F` is the sum of these limit masses over all sets
  `S`.
-/

@[expose] public section
noncomputable section
namespace HTProof.BoxTrace
open MeasureTheory Filter Topology
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ}
  {a b : ι → ℝ} {f : ℝ → (ι → ℝ) → ℂ}

/-- The functions `f_r` are integrable on the cube for all small `r > 0`, and they are bounded
almost everywhere by the integrable function `B`. -/
def Dom (L : ℝ) (f : ℝ → (ι → ℝ) → ℂ) (B : (ι → ℝ) → ℝ) : Prop :=
  IntegrableOn B (cube _ L) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn (f r) (cube _ L) ∧
    ∀ᵐ t ∂volume.restrict (cube _ L), ‖f r t‖ ≤ B t

/-- The functions `f_r` have a common integrable bound, and for `r → 0` their integrals over every
box in the cube with positive lower endpoints converge. -/
def Weak (L : ℝ) (f : ℝ → (ι → ℝ) → ℂ) : Prop :=
  (∃ B, Dom L f B) ∧ ∀ a b, Valid L a b → (∀ i, 0 < a i) →
    ∃ z, Tendsto (fun r => ∫ t in region a b, f r t) (𝓝[>] 0) (𝓝 z)

omit [DecidableEq ι] in
/-- The integral of an integrable function over the points of a box with a coordinate at most `c`
tends to zero for `c → 0`. -/
theorem tail_limit {B : (ι → ℝ) → ℝ} (hi : IntegrableOn B (cube _ L)) (h : Valid L a b) :
    Tendsto (fun c => ∫ t in region a b \ region (fun i => max c (a i)) b, B t)
      (𝓝[>] 0) (𝓝 0) := by
  let V (c : ℝ) := region (fun i => max c (a i)) b
  have hsub (c) : V c ⊆ region a b := fun t ht i hu =>
    ⟨lt_of_le_of_lt (le_max_right _ _) (ht i hu).1,(ht i hu).2⟩
  have hm (c) : MeasurableSet (V c) := measurableSet_region _ _
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (region a b)) (l := 𝓝[>] (0 : ℝ))
    (F := fun c => (V c)ᶜ.indicator B) (f := fun _ => 0)
    (fun t => ‖B t‖) (Eventually.of_forall fun c =>
      (hi.mono_set h.subset).aestronglyMeasurable.indicator (hm c).compl) ?_
    (hi.mono_set h.subset).norm ?_
  · rw [integral_zero] at H
    refine H.congr fun c => ?_
    rw [integral_indicator (hm c).compl,Measure.restrict_restrict (hm c).compl,
      Set.inter_comm,Set.sdiff_eq]
  · exact Eventually.of_forall fun c => Eventually.of_forall fun t => by
      simp only [Set.indicator]
      split
      · exact le_rfl
      · exact (norm_zero.le.trans (norm_nonneg _))
  · filter_upwards [ae_restrict_mem (measurableSet_region a b)] with t ht
    have hx : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c < t i :=
      eventually_all.mpr fun i => by
        filter_upwards [Ioo_mem_nhdsGT ((h i).1.trans_lt (ht i (Set.mem_univ _)).1)]
          with c hc using hc.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with c hc
    have hv : t ∈ V c := fun i hu => ⟨max_lt (hc i) (ht i hu).1,(ht i hu).2⟩
    exact (Set.indicator_of_notMem (show t ∉ (V c)ᶜ from fun h => h hv) B).symm

omit [DecidableEq ι] in
/-- **The integrals over all boxes converge**, also over those which touch zero. -/
theorem Weak.converges (hf : Weak L f) (h : Valid L a b) :
    ∃ z, Tendsto (fun r => ∫ t in region a b, f r t) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨⟨B,hi,hb⟩,hw⟩ := hf
  let V (c : ℝ) := region (fun i => max c (a i)) b
  have hsub (c) : V c ⊆ region a b := fun t ht i hu =>
    ⟨lt_of_le_of_lt (le_max_right _ _) (ht i hu).1,(ht i hu).2⟩
  have hm (c) : MeasurableSet (V c) := measurableSet_region _ _
  have ht : Tendsto (fun c => ∫ t in region a b \ V c, B t) (𝓝[>] 0) (𝓝 0) :=
    tail_limit hi h
  let z := fun r => ∫ t in region a b, f r t
  apply CompleteSpace.complete (f := Filter.map z (𝓝[>] (0 : ℝ)))
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  have hδ : 0 < ε/4 := by positivity
  have hx : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c < b i := eventually_all.mpr fun i => by
    filter_upwards [Ioo_mem_nhdsGT ((h i).1.trans_lt (h i).2.1)] with c hc using hc.2
  obtain ⟨c,hc,hc',hsmall⟩ := (Eventually.and (show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin)
    (hx.and (ht.eventually (gt_mem_nhds hδ)))).exists
  have hc0 : 0 < c := hc
  have hv : Valid L (fun i => max c (a i)) b := fun i =>
    ⟨(h i).1.trans (le_max_right _ _),max_lt (hc' i) (h i).2.1,(h i).2.2⟩
  obtain ⟨w,hw⟩ := hw _ _ hv (fun _ => hc0.trans_le (le_max_left _ _))
  refine ⟨Metric.ball w (ε/2),?_,fun x hx y hy => ?_⟩
  · change ∀ᶠ r in 𝓝[>] (0 : ℝ), z r ∈ Metric.ball w (ε/2)
    filter_upwards [hb,hw.eventually (Metric.ball_mem_nhds w hδ)] with r hr hr'
    have hle : dist (z r) (∫ t in V c, f r t) ≤ ∫ t in region a b \ V c, B t := by
      rw [dist_eq_norm,show z r = ∫ t in region a b, f r t from rfl,← setIntegral_sdiff (hm c) (hr.1.mono_set h.subset) (hsub c)]
      have hh := Set.Subset.trans (Set.sdiff_subset : region a b \ V c ⊆ region a b) h.subset
      exact norm_integral_le_of_norm_le (hi.mono_set hh)
        (ae_restrict_of_ae_restrict_of_subset hh hr.2)
    apply Metric.mem_ball.mpr
    apply lt_of_le_of_lt (dist_triangle (z r) (∫ t in V c, f r t) w)
    have hdist : dist (∫ t in V c, f r t) w < ε/4 := hr'
    change (∫ t in region a b \ V c, B t) < ε/4 at hsmall
    linarith
  · rw [Metric.mem_ball] at hx hy
    exact lt_of_le_of_lt (dist_triangle_right x y w) (by linarith)


omit [DecidableEq ι] in
/-- If the integrals over the cube tend to `z`, and those over the cubes `(c, L]^ι` to `g c`, then
`g c` tends to `z` for `c → 0`. -/
theorem Weak.trim (hf : Weak L f) (hL : 0 < L) {z : ℂ} {g : ℝ → ℂ}
    (hz : Tendsto (fun r => ∫ t in cube _ L, f r t) (𝓝[>] 0) (𝓝 z))
    (hg : ∀ c, 0 < c → c < L → Tendsto
      (fun r => ∫ t in region (fun _ => c) (fun _ => L), f r t) (𝓝[>] 0) (𝓝 (g c))) :
    Tendsto g (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨B,hi,hb⟩ := hf.1
  have h : Valid L (0 : ι → ℝ) (fun _ => L) := fun _ => ⟨le_rfl,hL,le_rfl⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tail_limit hi h)
  filter_upwards [Ioo_mem_nhdsGT hL] with c hc
  rw [show (fun i : ι => max c ((0 : ι → ℝ) i)) = fun _ => c from
    funext fun _ => max_eq_left hc.1.le,dist_comm]
  apply le_of_tendsto (hz.dist (hg c hc.1 hc.2))
  filter_upwards [hb] with r hr
  have hsub : region (fun _ : ι => c) (fun _ => L) ⊆ cube _ L :=
    fun _ ht i hu => ⟨hc.1.trans (ht i hu).1,(ht i hu).2⟩
  rw [dist_eq_norm,← setIntegral_sdiff (measurableSet_region _ _) hr.1 hsub]
  exact norm_integral_le_of_norm_le (hi.mono_set Set.sdiff_subset)
    (ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hr.2)

variable {S : Finset ι}

/-- The limit for `r → 0` of the masses in the box `(a, b]` of the densities `w_r` on the face where
exactly the coordinates in `S` are zero. -/
def weakMass (S : Finset ι) (w : ℝ → Density S) (a b : ι → ℝ) :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r => mass S (w r) a b)

/-- The masses of the densities `w_r` in a box tend to `weakMass`. -/
theorem Weak.mass_limit {w : ℝ → Density S} (hw : Weak L w) (h : Valid L a b) :
    Tendsto (fun r => mass S (w r) a b) (𝓝[>] 0) (𝓝 (weakMass S w a b)) := by
  have ht : ∃ z, Tendsto (fun r => mass S (w r) a b) (𝓝[>] 0) (𝓝 z) := by
    by_cases hs : S ⊆ zeros a
    · simp only [mass,ite_eq_left hs]
      exact hw.converges (fun i => h i)
    · simp only [mass,ite_eq_right hs]
      exact ⟨_,tendsto_const_nhds⟩
  obtain ⟨z,hz⟩ := ht
  rwa [weakMass,hz.limUnder_eq]

/-- The limit of the masses is an additive function of the boxes. -/
theorem Weak.splits {w : ℝ → Density S} (hw : Weak L w) : Splits L (weakMass S w) := by
  intro a b h i c hl hu
  obtain ⟨B,_,hb⟩ := hw.1
  refine tendsto_nhds_unique (hw.mass_limit h)
    (((hw.mass_limit (h.left i hl hu)).add (hw.mass_limit (h.right i hl hu))).congr' ?_)
  filter_upwards [hb] with r hr using (splits_mass S hr.1 h i c hl hu).symm

/-- **The trace of the limit of the masses** at a box is its value if `S` is the set of the sides
which touch zero, and zero if not. -/
theorem Weak.shrink_limit {w : ℝ → Density S} (hw : Weak L w) (h : Valid L a b) :
    Tendsto (fun r => weakMass S w a (shrink a b r)) (𝓝[>] 0)
      (𝓝 (if S = zeros a then weakMass S w a b else 0)) := by
  by_cases he : S = zeros a
  · rw [ite_eq_left he]
    have hfix (r : ℝ) : (fun j : ↥Sᶜ => shrink a b r j) = fun j : ↥Sᶜ => b j := by
      funext j
      exact ite_eq_right (fun hj => Finset.mem_compl.mp j.prop (he.symm.subset ((mem_zeros _).mpr hj)))
    simp only [weakMass,mass,hfix]
    exact tendsto_const_nhds
  rw [ite_eq_right he]
  by_cases hs : S ⊆ zeros a
  · obtain ⟨i,hi,hi'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
    obtain ⟨B,hB,hb⟩ := hw.1
    have hv := integral_vanish hB (fun _ j => a j) (fun r j => shrink a b r j)
      (h.shrink.mono fun _ hr j => hr j) ⟨i,Finset.mem_compl.mpr hi'⟩
      (fun _ => ite_eq_left ((mem_zeros i).mp hi))
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [h.shrink] with r hr
    apply le_of_tendsto (hw.mass_limit hr).norm
    filter_upwards [hb] with u hu
    rw [mass,ite_eq_left hs]
    have hh : Valid L (fun j : ↥Sᶜ => a j) (fun j => shrink a b r j) := fun j => hr j
    exact norm_integral_le_of_norm_le (hB.mono_set hh.subset)
      (ae_restrict_of_ae_restrict_of_subset hh.subset hu.2)
  · have hh : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    simp only [weakMass,mass,ite_eq_right hs,hh.limUnder_eq]
    exact tendsto_const_nhds

/-- **An additive function is the sum of its boundary contributions.** Let `F` be additive, and let
its trace at every box be the limit of the masses of the densities for the set of the zeros of this
box. Then `F` is the sum over all sets `S` of the limits of the masses. -/
theorem eq_of_weak {w : ∀ S : Finset ι, ℝ → Density S} (hw : ∀ S, Weak L (w S))
    {F : (ι → ℝ) → (ι → ℝ) → ℂ} (hF : Splits L F)
    (ht : ∀ x y, Valid L x y → Tendsto (fun r => F x (shrink x y r)) (𝓝[>] 0)
      (𝓝 (weakMass (zeros x) (w (zeros x)) x y))) (h : Valid L a b) :
    F a b = ∑ S, weakMass S (w S) a b := by
  let G := fun x y => ∑ S, weakMass S (w S) x y
  have hg : Splits L G := by
    intro x y hv i c hl hu
    simp only [G,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => (hw S).splits hv i c hl hu
  have hd (x y) (hv : Valid L x y) :
      Tendsto (fun r => F x (shrink x y r) - G x (shrink x y r)) (𝓝[>] 0) (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun S _ => (hw S).shrink_limit hv
    simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hsum
    simpa only [sub_self] using (ht x y hv).sub hsum
  refine eq_of_traces hF hg (fun x y hv he => ?_) (fun x y hv _ => hd x y hv) h
  have hs (r) : shrink x y r = y := by
    funext i
    exact ite_eq_right (fun hi => Finset.notMem_empty i (he ▸ (mem_zeros _).mpr hi))
  have ht' := hd x y hv
  simp only [hs] at ht'
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht')

omit [DecidableEq ι] in
/-- A constant function satisfies `Weak`. -/
theorem weak_const (z : ℂ) : Weak (ι := ι) L (fun _ _ => z) := by
  have hi : IntegrableOn (fun _ : ι → ℝ => z) (cube _ L) := by
    refine integrableOn_const ?_
    unfold cube region
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => measure_Ioc_lt_top.ne
  exact ⟨⟨_,hi.norm,Eventually.of_forall fun _ => ⟨hi,Eventually.of_forall fun _ => le_rfl⟩⟩,
    fun _ _ _ _ => ⟨_,tendsto_const_nhds⟩⟩

/-- For a constant density the limit of the masses is its mass. -/
theorem weakMass_const (z : ℂ) :
    weakMass S (fun _ _ => z) a b = mass S (fun _ => z) a b :=
  (show Tendsto (fun _ : ℝ => mass S (fun _ => z) a b) (𝓝[>] 0)
    (𝓝 (mass S (fun _ => z) a b)) from tendsto_const_nhds).limUnder_eq

end HTProof.BoxTrace
end

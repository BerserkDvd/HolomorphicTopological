module

public import HTProof.Universal.DefectJoint

/-!
# Gaussian moments of a function of the positions

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The function `kernel` of a
graph at fixed Schwinger times is the product of its Gaussian, of the functions `y = x̄/t` for a
word of edges and holomorphic directions, and of the functions `s = x/√t` for a set of edges and
topological directions. For a connected graph it is integrable (`kernel_integrable`).

Let `f` be a function of the positions of points along the defect and of normal positions. Its
`moment` is the integral of `f` times the kernel of a graph `G` along the defect and the kernel of a
graph `B` in the normal directions. Let `B` be connected, let all derivatives of `f` be bounded by
multiples of the Gaussian of an auxiliary graph `A` at fixed times, and let `G` be connected
together with the edges of `A`. Then this integral converges absolutely (`moment_fibre`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
variable {n p m h t r s k l a : ℕ} {G : Graph (n+1) m} {B : Graph (p+1) m}

/-- The Gaussian of a graph at the times `u`, times the functions `y` for the word `q` and the
functions `s` for the set `R` of edges and topological directions. -/
def kernel (G : Graph (n+1) m) (q : Fin k → Fin m × Fin h)
    (R : Finset (Fin m × Fin t)) (u : Times m) (x : Positions n h t) :=
  G.ysProd Finset.univ q R (x,u) * G.anchoredWeight 0 0 (x,u)

/-- The kernel of a graph is continuous in the positions. -/
theorem kernel_cont (q : Fin k → Fin m × Fin h) (R : Finset (Fin m × Fin t))
    {u : Times m} (hu : ∀ i, 0 < u i) : Continuous (kernel G q R u) :=
  continuous_fibre_of_differentiableAt
    (f := fun z : GraphSpace n m h t =>
      G.ysProd Finset.univ q R z * G.anchoredWeight 0 0 z)
    fun x => G.differentiableAt_ysProd_weight hu Finset.univ q R x

/-- For a connected graph the kernel is integrable over the positions. -/
theorem kernel_integrable (hg : G.Connected) (q : Fin k → Fin m × Fin h)
    (R : Finset (Fin m × Fin t)) {u : Times m} (hu : ∀ i, 0 < u i) :
    Integrable (kernel G q R u) volume := by
  have hi := ((G.gauss1_anchoredWeight (H := h) (T := t) hg 0 0).mul_poly1
    (G.poly1_ysProd Finset.univ q R)).integrable_fibre (μ := volume) hu
  exact hi.congr (.of_forall fun x => mul_comm _ _)

/-- The Gaussian of an auxiliary graph `A` times the kernel has a Gaussian bound in the positions,
uniformly for times in a compact set of positive times. -/
theorem kernel_gauss (A : Graph (n+1) a) (hg : (G.append A).Connected)
    {τ : Times a} (hτ : ∀ i, 0 < τ i)
    (R : Finset (Fin m × Fin t)) (q : Fin k → Fin m × Fin h)
    {S : Set (Times m)} (hs : IsCompact S) (hp : S ⊆ posTimes m) :
    GaussOn S (fun z : GraphSpace n m h t => envelope A τ z.1 * ‖kernel G q R z.2 z.1‖) := by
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
  have hb := (G.poly1_ysProd Finset.univ q R).2 S hs hp
  refine ha.of_norm_le_mul hb.1 fun x u _ => le_of_eq ?_
  simp only [kernel,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  ring

/-- The function `f` times the kernel of `B` in the normal positions and the kernel of `G` in the
positions along the defect. -/
def integrandMoment (G : Graph (n+1) m) (B : Graph (p+1) m)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r)
    (R : Finset (Fin m × Fin t)) (S : Finset (Fin m × Fin s))
    (f : JointSpace n p h t r s → ℂ) (u : Times m) (z : JointSpace n p h t r s) :=
  f z * kernel B w S u z.2 * kernel G q R u z.1

/-- The integral of `f` times the two kernels over all positions. -/
def moment (G : Graph (n+1) m) (B : Graph (p+1) m)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r)
    (R : Finset (Fin m × Fin t)) (S : Finset (Fin m × Fin s))
    (f : JointSpace n p h t r s → ℂ) (u : Times m) :=
  ∫ z, integrandMoment G B q w R S f u z

variable (q : Fin k → Fin m × Fin h) (w : Fin l → Fin m × Fin r)
  (R : Finset (Fin m × Fin t)) (S : Finset (Fin m × Fin s))
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ i, 0 < τ i) {u : Times m} (hu : ∀ i, 0 < u i)
  {f : JointSpace n p h t r s → ℂ} (hf : Enveloped (fun z => envelope A τ z.1) f)

include hg hb hτ hu hf in
/-- The integral `moment` converges absolutely at positive times, if `B` is connected, `G` is
connected together with the edges of `A`, and `f` decays as the Gaussian of `A`. -/
theorem moment_fibre : Integrable (integrandMoment G B q w R S f u) volume := by
  obtain ⟨D,c,C,hc,hgk⟩ := kernel_gauss A hg hτ R q (isCompact_singleton (x := u))
    (Set.singleton_subset_iff.mpr hu)
  obtain ⟨M,hm⟩ := hf.exists_norm_le
  have hi := (((integrable_exp_norm (volume : Measure (Positions n h t)) D hc).const_mul C).mul_prod
    (kernel_integrable hb w S hu).norm).const_mul |M|
  have hco : Continuous (integrandMoment G B q w R S f u) :=
    (hf.1.continuous.mul ((kernel_cont w S hu).comp continuous_snd)).mul
      ((kernel_cont q R hu).comp continuous_fst)
  refine hi.mono' hco.aestronglyMeasurable (.of_forall fun ⟨x,y⟩ => ?_)
  have hp' := (envelope_mem A hτ x).1.le
  have h1 := hgk x u rfl
  rw [Real.norm_of_nonneg (mul_nonneg hp' (norm_nonneg _))] at h1
  have h3 : ‖f (x,y)‖ ≤ |M| * envelope A τ x :=
    (hm (x,y)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp')
  simp only [integrandMoment,norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc,mul_comm ‖kernel B w S u y‖,← mul_assoc (envelope A τ x)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (abs_nonneg _)

end HTProof.Graph.Defect
end

module

public import HTProof.Universal.DefectCurrents

/-!
# Gaussian moments and integration by parts

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Let `G` be a graph in the tangential directions and `B` a graph in the normal directions, whose
edges are some of those of `G` (the embedding `j₀`). The integral `moment` over all positions
contains a function `f`, the Gaussians of the edges of both graphs, the factors `x̄ / t` along the
edges in the words `q` and `w`, and the factors `x^ℝ / √t` along the edges in the sets `R` and `S`,
where `t` is the Schwinger time of the edge. It converges absolutely (`moment_fibre`, `fibre`).

For every vertex consider the sum of the factors `x̄ / t` over the edges at the vertex, with the
sign of their direction. A factor `x̄ / t` along an edge is a linear combination of these sums. The
coefficients are the matrices `C` for `G` and `E` for `B` (`Graph.IsResponse`). By partial
integration such a sum becomes the holomorphic derivative of `f` in the position of the vertex. This
removes the first letter of a word: for the tangential directions in `moment_tangent`, and for the
normal directions in `moment_normal`. The last vertex of `B` is the defect at the origin, and the
others are the bulk vertices.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n p m b h t r s k l a : ℕ} {G : Graph (n+1) m} {B : Graph (p+1) b}

/-- The function `f` of the positions times the factors `x̄ / t` along the edges in `w` and
`x^ℝ / √t` along those in `S` with the Gaussians of `B` in the normal positions, and times the same
for `q`, `R` and `G` in the tangential positions. -/
def integrandMoment (G : Graph (n+1) m) (B : Graph (p+1) b) (j₀ : Fin b ↪ Fin m)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)
    (R : Finset (Fin m × Fin t)) (S : Finset (Fin b × Fin s))
    (f : JointSpace n p h t r s → ℂ) (u : Times m) (z : JointSpace n p h t r s) :=
  f z * Defect.kernel B w S (u ∘ j₀) z.2 * Defect.kernel G q R u z.1

/-- The integral of `integrandMoment` over all positions, at the times `u` of the edges of `G`. -/
def moment (G : Graph (n+1) m) (B : Graph (p+1) b) (j₀ : Fin b ↪ Fin m)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)
    (R : Finset (Fin m × Fin t)) (S : Finset (Fin b × Fin s))
    (f : JointSpace n p h t r s → ℂ) (u : Times m) :=
  ∫ z, integrandMoment G B j₀ q w R S f u z

section
variable (j₀ : Fin b ↪ Fin m) (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)
  (R : Finset (Fin m × Fin t)) (S : Finset (Fin b × Fin s))
  (A : Graph (n+1) a) (hg : (G.append A).Connected) (hb : B.Connected)
  {τ : Times a} (hτ : ∀ i, 0 < τ i) {u : Times m} (hu : ∀ i, 0 < u i)
  {f : JointSpace n p h t r s → ℂ} (hf : Enveloped (fun z => envelope A τ z.1) f)

include hg hb hτ hu hf in
/-- The integrand is absolutely integrable over the positions, if `B` is connected and `G` is
connected together with the auxiliary edges which give the decay of `f`. -/
theorem moment_fibre : Integrable (integrandMoment G B j₀ q w R S f u) volume := by
  obtain ⟨D,c,C,hc,hgk⟩ := kernel_gauss A hg hτ R q (isCompact_singleton (x := u))
    (Set.singleton_subset_iff.mpr hu)
  obtain ⟨M,hm⟩ := hf.exists_norm_le
  have hi := (((integrable_exp_norm (volume : Measure (Positions n h t)) D hc).const_mul C).mul_prod
    (kernel_integrable hb w S (u := u ∘ j₀) (fun i => hu _)).norm).const_mul |M|
  have hco : Continuous (integrandMoment G B j₀ q w R S f u) :=
    (hf.1.continuous.mul ((kernel_cont w S (u := u ∘ j₀) (fun i => hu _)).comp continuous_snd)).mul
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
  rw [mul_assoc,mul_assoc,mul_comm ‖Defect.kernel B w S (u ∘ j₀) y‖,← mul_assoc (envelope A τ x)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (abs_nonneg _)

end

variable (j₀ : Fin b ↪ Fin m)
variable {u : Times m} {C : Fin m → Fin n → ℂ} {E : Fin b → Fin p → ℂ}
variable {v : Fin (n+1)} {f : JointSpace (n+1) p h t r s → ℂ}
  (hg : G.Connected) (hb : B.Connected) (hu : ∀ i, 0 < u i)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
  (R : Finset (Fin m × Fin t)) (S : Finset (Fin b × Fin s))
include hg hb hu hf

/-- The integrand is absolutely integrable over the positions for connected graphs `G` and `B`, if
`f` with all its derivatives is bounded by a Gaussian in the tangential position of one vertex. -/
theorem fibre (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r) :
    Integrable (integrandMoment G.lift B j₀ q w R S f u) volume :=
  moment_fibre j₀ q w R S (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos) hu hf

/-- **Partial integration in a normal direction.** The first factor `x̄ / t` of the word `w`, along
an edge of `B`, is replaced by the sum over the vertices of `B` other than the last of a coefficient
of `E` times the derivative of `f` in the normal position of the vertex. -/
theorem moment_normal (hB : B.IsResponse (u ∘ j₀) E)
    (q : Fin k → Fin m × Fin h) (w : Fin (l+1) → Fin b × Fin r) :
    moment G.lift B j₀ q w R S f u =
      ∑ j, E (w 0).1 j * moment G.lift B j₀ q (Fin.tail w) R S (normalDeriv j (w 0).2 f) u := by
  have hi (j) := fibre j₀ hg hb hu (f := normalDeriv j (w 0).2 f) (holo_test _ hf) R S q (Fin.tail w)
  unfold moment
  rw [inner_normal (fibre j₀ hg hb hu hf R S q w)]
  simp_rw [fun j => inner_normal (hi j)]
  conv_rhs => arg 2; ext j; rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hi j).integral_prod_left.const_mul (E (w 0).1 j)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he := pinned_step hB (fun i => hu _) (pinned_tame hb (fun i => hu _) (second_slice hf x)) w S
  simp_rw [normal_slice hf] at he
  simp only [integrandMoment,integral_mul_const,he,Finset.sum_mul]
  simp only [mul_assoc]

/-- **Partial integration in a tangential direction.** The first factor `x̄ / t` of the word `q`,
along an edge of `G`, is replaced by the sum over the vertices other than the last of a coefficient
of `C` times the derivative of `f` in the tangential position of the vertex. -/
theorem moment_tangent (hG : G.IsResponse u C)
    (q : Fin (k+1) → Fin m × Fin h) (w : Fin l → Fin b × Fin r) :
    moment G.lift B j₀ q w R S f u =
      ∑ j : Fin n, C (q 0).1 j *
        moment G.lift B j₀ (Fin.tail q) w R S (tangential j.castSucc (q 0).2 f) u := by
  have hi (j : Fin n) := fibre j₀ hg hb hu (f := tangential j.castSucc (q 0).2 f)
    (holo_test _ hf) R S (Fin.tail q) w
  unfold moment
  rw [inner_tangent (fibre j₀ hg hb hu hf R S q w)]
  simp_rw [fun j => inner_tangent (hi j)]
  conv_rhs => arg 2; ext j; rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hi j).integral_prod_right.const_mul (C (q 0).1 j)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he := G.testMoment_succ hG hu (G.lift_tame hg hu (v₀ := v) (first_slice hf y)) q R
  simp_rw [tangent_slice hf] at he
  have hs (b : JointSpace (n+1) p h t r s → ℂ) {i : ℕ} (a : Fin i → Fin m × Fin h) :
      (∫ x, integrandMoment G.lift B j₀ a w R S b u (x,y)) =
        G.testMoment (fun x => b (x,y)) a R u * Defect.kernel B w S (u ∘ j₀) y := by
    rw [testMoment,← integral_mul_const]
    exact integral_congr_ae (.of_forall fun _ => mul_right_comm _ _ _)
  simp only [hs,he,Finset.sum_mul,mul_assoc]

end HTProof.Graph.Defect.Intrinsic
end

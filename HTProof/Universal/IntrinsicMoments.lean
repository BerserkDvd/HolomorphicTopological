module

public import HTProof.Universal.DefectCurrents

/-!
# Integration by parts with fewer normal edges

Section 7, U8(d). A normal current differentiates only the
unconfined variables. Its response matrix uses the restricted
clocks, while a tangent current uses the full graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n p m b h t r s k l a : ℕ} {G : Graph (n+1) m} {B : Graph (p+1) b}

def integrandMoment (G : Graph (n+1) m) (B : Graph (p+1) b) (j₀ : Fin b ↪ Fin m)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r)
    (R : Finset (Fin m × Fin t)) (S : Finset (Fin b × Fin s))
    (f : JointSpace n p h t r s → ℂ) (u : Times m) (z : JointSpace n p h t r s) :=
  f z * Defect.kernel B w S (u ∘ j₀) z.2 * Defect.kernel G q R u z.1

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

theorem fibre (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r) :
    Integrable (integrandMoment G.lift B j₀ q w R S f u) volume :=
  moment_fibre j₀ q w R S (pin v) (hg.lift_append_pin v) hb (fun _ => one_pos) hu hf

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

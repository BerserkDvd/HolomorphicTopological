module

public import HTProof.Universal.IntrinsicMoments
public import HTProof.Universal.DefectLocalization

/-!
# Joint Gaussian moments on the defect diagonal

Section 7, U8(d). Tangent coordinates collapse to a common point
and normal coordinates to zero. The two responses have different
domains of edges. The same dilation acts on both sets of times.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open MeasureTheory Filter Topology
variable {n p m b h t r s k l : ℕ} {G : Graph (n+1) m} {B : Graph (p+1) b}
  {u : Times m} {C : Fin m → Fin n → ℂ} {E : Fin b → Fin p → ℂ}

def jointJet (C : Fin m → Fin n → ℂ) (E : Fin b → Fin p → ℂ) (w : Fin l → Fin b × Fin r) :
    (k : ℕ) → (Fin k → Fin m × Fin h) → (JointSpace (n+1) p h t r s → ℂ) → ℂ
  | 0, _, f => normalJet E l w f
  | k+1, q, f => ∑ j : Fin n, C (q 0).1 j *
      jointJet C E w k (Fin.tail q) (tangential j.castSucc (q 0).2 f)

variable (j₀ : Fin b ↪ Fin m) {v : Fin (n+1)} {f : JointSpace (n+1) p h t r s → ℂ}
  (hg : G.Connected) (hb : B.Connected) (hu : ∀ i, 0 < u i)
  (hf : Enveloped (fun z => envelope (pin v) 1 z.1) f)
  (R : Finset (Fin m × Fin t)) (S : Finset (Fin b × Fin s))
include hg hb hu hf

theorem moment_nil (q : Fin 0 → Fin m × Fin h) (w : Fin 0 → Fin b × Fin r) :
    Tendsto (fun a : ℝ => (a ^ Defect.dimension n p h t r s)⁻¹ •
      moment G.lift B j₀ q w R S f (a ^ 2 • u)) (𝓝[>] 0)
      (𝓝 (((∫ z, f (fun _ => z,0)) * G.sMoment h R u) * B.sMoment r S (u ∘ j₀))) := by
  obtain ⟨D,hD⟩ := hf.exists_norm_le
  have hi : Integrable (fun z : Space h t => D * Real.exp (-Space.esq z)) volume := by
    simpa using (integrable_exp_esq (H := h) (T := t) (t := 1 / 2) (by norm_num)).const_mul D
  have hbound (x : Positions (n+1) h t) (y : Positions p r s) :
      ‖f (x,y)‖ ≤ D * Real.exp (-Space.esq (x v)) := by
    simpa only [envelope,quad_pin,Pi.one_apply,div_one] using hD (x,y)
  let F := fun (a : ℝ) y x => integrandMoment G.lift B j₀ q w R S f (a ^ 2 • u) (x,y)
  have hp (a : ℝ) (ha : 0 < a) : ∀ i, 0 < (a ^ 2 • u) i :=
    fun i => mul_pos (pow_pos ha _) (hu i)
  have hI (a : ℝ) (ha : 0 < a) (y) : Integrable (F a y) volume := by
    have ha' := (G.lift_tame hg (hp a ha) (v₀ := v) (first_slice hf y)).integrable_mul_ysProd
      (hp a ha) Finset.univ q R
    exact (ha'.mul_const (Defect.kernel B w S ((a ^ 2 • u) ∘ j₀) y)).congr
      (.of_forall fun _ => mul_right_comm _ _ _)
  rw [dimension_eq]
  refine (tendsto_defect_diagonal v hf.1.continuous hi hbound (G.integrable_sMoment hg hu R)
    (B.integrable_sMoment hb (t := u ∘ j₀) (fun i => hu _) S) F hI ?_).congr'
      (eventually_nhdsWithin_of_forall fun a ha => ?_)
  swap
  · simp only [moment,inner_tangent (fibre j₀ hg hb (hp a ha) hf R S q w),F]
  · intro a ha y x z
    have hx : (a ^ 2 • u) ∘ j₀ = a ^ 2 • (u ∘ j₀) := rfl
    simp [-scaleST_apply,hx,F,integrandMoment,Defect.kernel,ysProd,sProd,anchoredWeight,planeWave,
      G.lift_edge_fromOrigin,pinned_scaled_edge,sCoord_scaleST ha,weightAt_scaleST ha]
    ring

theorem moment_normal_limit (hB : B.IsResponse (u ∘ j₀) E)
    (q : Fin 0 → Fin m × Fin h) (w : Fin l → Fin b × Fin r) :
    Tendsto (fun a : ℝ => (a ^ Defect.dimension n p h t r s)⁻¹ •
      moment G.lift B j₀ q w R S f (a ^ 2 • u)) (𝓝[>] 0)
      (𝓝 (normalJet E l w f * G.sMoment h R u * B.sMoment r S (u ∘ j₀))) := by
  induction l generalizing f with
  | zero =>
    rw [normalJet]
    exact moment_nil j₀ hg hb hu hf R S q w
  | succ l ih =>
    rw [normalJet,Finset.sum_mul,Finset.sum_mul]
    have ht := tendsto_finsetSum Finset.univ (fun j _ =>
      (ih (f := normalDeriv j (w 0).2 f) (holo_test _ hf) (Fin.tail w)).const_mul (E (w 0).1 j))
    simp only [mul_assoc] at ht ⊢
    refine ht.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    have hp : ∀ i, 0 < (a ^ 2 • u) i := fun i => mul_pos (pow_pos ha _) (hu i)
    have hv : (a ^ 2 • u) ∘ j₀ = a ^ 2 • (u ∘ j₀) := rfl
    simp only [moment_normal j₀ hg hb hp hf R S (hv.symm ▸ hB.scale (a ^ 2)) q w,
      Finset.smul_sum,mul_smul_comm]

theorem moment_limit (hG : G.IsResponse u C) (hB : B.IsResponse (u ∘ j₀) E)
    (q : Fin k → Fin m × Fin h) (w : Fin l → Fin b × Fin r) :
    Tendsto (fun a : ℝ => (a ^ Defect.dimension n p h t r s)⁻¹ •
      moment G.lift B j₀ q w R S f (a ^ 2 • u)) (𝓝[>] 0)
      (𝓝 (jointJet C E w k q f * G.sMoment h R u * B.sMoment r S (u ∘ j₀))) := by
  induction k generalizing f with
  | zero =>
    rw [jointJet]
    exact moment_normal_limit j₀ hg hb hu hf R S hB q w
  | succ k ih =>
    rw [jointJet,Finset.sum_mul,Finset.sum_mul]
    have ht := tendsto_finsetSum Finset.univ (fun j : Fin n => fun _ =>
      (ih (f := tangential j.castSucc (q 0).2 f) (holo_test _ hf) (Fin.tail q)).const_mul
        (C (q 0).1 j))
    simp only [mul_assoc] at ht ⊢
    refine ht.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    have hp : ∀ i, 0 < (a ^ 2 • u) i := fun i => mul_pos (pow_pos ha _) (hu i)
    simp only [moment_tangent j₀ hg hb hp hf R S (hG.scale (a ^ 2)) q w,
      Finset.smul_sum,mul_smul_comm]

end HTProof.Graph.Defect.Intrinsic
end

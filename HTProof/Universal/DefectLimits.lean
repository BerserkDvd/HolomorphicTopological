module

public import HTProof.Universal.DefectProduct

/-!
# Integration on common Schwinger cubes and faces

Section 7, U6 and U8(a,b). The same majorant controls the whole box
and every unit face, for any component of the time form.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect

open MeasureTheory Filter Topology

variable {m : ℕ} {f : Times (m+1) → ℂ} {L : ℝ}

def cube (m : ℕ) (L : ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L

def exponent (m : ℕ) : ℝ := -1 + 1 / (2 * ((m : ℝ)+1))

theorem exponent_gt (m : ℕ) : -1 < exponent m :=
  lt_add_of_pos_right _ (by positivity)

theorem Majorized.bound (hf : Majorized f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ timeCube (m+1), ‖f t‖ ≤ C * ∏ i, t i ^ exponent m := by
  obtain ⟨C,h0,h⟩ := hf.2
  exact ⟨C,h0,fun t ht => le_prod_rpow_of_forall_le_sqrt (norm_nonneg _) h0 t
    (fun i => (ht i (Set.mem_univ _)).1) (h t ht)⟩

theorem Majorized.face (hf : Majorized f) (e : Fin (m+1)) :
    IntegrableOn (fun x => f (faceTimes e x)) (timeCube m) volume := by
  obtain ⟨C,_,h⟩ := hf.bound
  have hc : ContinuousOn (fun x => f (faceTimes e x)) (timeCube m) :=
    fun x hx => ((hf.1 _ (faceTimes_pos e hx)).comp (continuous_faceTimes e).continuousAt
      ).continuousWithinAt
  refine Integrable.mono' ((integrableOn_prod_rpow m (exponent_gt m)).const_mul C)
    (hc.aestronglyMeasurable measurableSet_timeCube) ?_
  refine (ae_restrict_iff' measurableSet_timeCube).mpr (Eventually.of_forall fun x hx => ?_)
  have ht : faceTimes e x ∈ timeCube (m+1) := by
    change ∀ i, i ∈ Set.univ → faceTimes e x i ∈ Set.Ioc (0 : ℝ) 1
    rw [Fin.forall_iff_succAbove e]
    refine ⟨fun _ => by simp [faceTimes_same],fun j _ => ?_⟩
    rw [faceTimes_succAbove]
    exact hx j (Set.mem_univ _)
  have hb := h _ ht
  rw [Fin.prod_univ_succAbove _ e] at hb
  simpa only [faceTimes_same,faceTimes_succAbove,Real.one_rpow,one_mul] using hb

theorem scaled_bound (hL : 0 < L) (hf : Majorized (fun t => f (L • t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ cube (m+1) L, ‖f t‖ ≤ C * ∏ i, t i ^ exponent m := by
  obtain ⟨C,h0,h⟩ := hf.bound
  refine ⟨C * ∏ _ : Fin (m+1), (L⁻¹)^exponent m, mul_nonneg h0
    (Finset.prod_nonneg fun _ _ => by positivity),fun t ht => ?_⟩
  have ht' : L⁻¹ • t ∈ timeCube (m+1) := by
    intro i _
    exact ⟨mul_pos (inv_pos.mpr hL) (ht i (Set.mem_univ _)).1,
      (inv_mul_le_iff₀ hL).mpr (by rw [mul_one]; exact (ht i (Set.mem_univ _)).2)⟩
  have he := h _ ht'
  rw [smul_inv_smul₀ hL.ne'] at he
  rw [mul_assoc,← Finset.prod_mul_distrib]
  refine he.trans_eq (congrArg (C * ·) (Finset.prod_congr rfl fun i _ => ?_))
  exact Real.mul_rpow (inv_pos.mpr hL).le (ht i (Set.mem_univ _)).1.le

theorem integrable (hL : 0 < L) (hf : Majorized (fun t => f (L • t))) :
    IntegrableOn f (cube (m+1) L) volume := by
  obtain ⟨C,_,h⟩ := scaled_bound hL hf
  have hm : MeasurableSet (cube (m+1) L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hc : ContinuousOn f (cube (m+1) L) := by
    intro t ht
    have he : (fun x => f (L • (L⁻¹ • x))) = f := by
      funext x
      rw [smul_inv_smul₀ hL.ne']
    have hh := (hf.1 (L⁻¹ • t) (fun i => mul_pos (inv_pos.mpr hL)
      (ht i (Set.mem_univ _)).1)).comp (f := fun x => L⁻¹ • x) (by fun_prop)
    rw [← he]
    exact hh.continuousWithinAt
  refine Integrable.mono' ((integrableOn_prod_rpow_Ioc (m+1) (exponent_gt m) hL.le).const_mul C)
    (hc.aestronglyMeasurable hm) ?_
  exact (ae_restrict_iff' hm).mpr (Eventually.of_forall fun t ht => h t ht)

theorem cutoff (hL : 0 < L) (hf : Majorized (fun t => f (L • t))) :
    Tendsto (fun ε : ℝ => ∫ t in Set.Icc (fun _ => ε) (fun _ => L), f t) (𝓝[>] 0)
      (𝓝 (∫ t in cube (m+1) L, f t)) :=
  tendsto_setIntegral_Icc_const (integrable hL hf)

theorem Majorized.small (hf : Majorized f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L ≤ 1 →
      ‖∫ t in cube (m+1) L, f t‖ ≤ C * Real.sqrt L := by
  obtain ⟨C,h0,h⟩ := hf.bound
  let δ : ℝ := 1 / (2 * ((m : ℝ)+1))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨C * (1/δ)^(m+1),by positivity,fun L hL h1 => ?_⟩
  have hm : MeasurableSet (cube (m+1) L) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hb := (integrableOn_prod_rpow_Ioc (m+1) (exponent_gt m) hL.le).const_mul C
  have hv : ∀ t ∈ cube (m+1) L, ‖f t‖ ≤ C * ∏ i, t i ^ exponent m :=
    fun t ht => h t fun i hi => ⟨(ht i hi).1,(ht i hi).2.trans h1⟩
  refine (norm_integral_le_of_norm_le hb
    ((ae_restrict_iff' hm).mpr (Eventually.of_forall fun t ht => hv t ht))).trans_eq ?_
  have he : exponent m + 1 = δ := by unfold exponent δ; ring
  have hz : (L ^ δ) ^ (m+1) = Real.sqrt L := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL.le,Real.sqrt_eq_rpow]
    congr 1
    unfold δ
    push_cast
    field_simp
  rw [integral_const_mul,integral_prod_rpow_Ioc (m+1) (exponent_gt m) hL.le,
    he,div_pow,hz,one_div,inv_pow]
  ring

end HTProof.Graph.Defect
end

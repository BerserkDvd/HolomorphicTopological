module

public import HTProof.Universal.DefectSmear

/-!
# The inner ratio cube in the induced edge order

Section 7, U8(d). Rename the edges of a cut, including the punctured
index set of each face. The resulting radial integral is the sum of
ordinary upper faces of the smaller graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {m k h t r s : ℕ} {S : Finset (Fin (m+1))}

def rimFlux : {n : ℕ} → (Fin n → Times n → ℂ) → ℝ → ℂ
  | 0, _, _ => 0
  | n+1,F,a => ∑ e, ∫ u in timeCube n,
      (a : ℂ)^n * F e (Fin.insertNth (α := fun _ => ℝ) e a (a • u))

def punctured (σ : Fin (k+1) ≃ ↥S) (e : Fin (k+1)) :
    Fin k ≃ ↥(S.erase (σ e).val) :=
  Equiv.ofBijective
    (fun j => ⟨(σ (e.succAbove j)).val,Finset.mem_erase.mpr ⟨
      fun he => Fin.succAbove_ne _ _ (σ.injective (Subtype.ext he)),(σ _).prop⟩⟩) (by
      constructor
      · intro i j h
        have hh : (σ (e.succAbove i)).val = (σ (e.succAbove j)).val := congrArg (fun x : ↥(S.erase (σ e).val) => x.val) h
        exact Fin.succAbove_right_injective (σ.injective (Subtype.ext hh))
      · rintro ⟨i,hi⟩
        obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hi
        obtain ⟨j,hj⟩ := σ.surjective ⟨i,hs⟩
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ e from by
          intro h
          subst j
          exact hne (congrArg Subtype.val hj.symm))
        exact ⟨l,Subtype.ext (congrArg (fun v : ↥S => v.val) hj)⟩)

theorem punctured_integral (σ : Fin (k+1) ≃ ↥S) (e : Fin (k+1))
    (f : (↥(S.erase (σ e).val) → ℝ) → ℂ) :
    (∫ u in BoxTrace.cube _ 1, f u) =
      ∫ u in timeCube k, f (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (punctured σ e) u) := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (punctured σ e)
  have he (u : Times k) (i) : φ u (punctured σ e i) = u i :=
    MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have hpre : φ ⁻¹' BoxTrace.cube _ 1 = timeCube k := by
    ext u
    simp only [Set.mem_preimage,BoxTrace.cube,BoxTrace.region,timeCube,Set.mem_pi,
      Set.mem_univ,true_implies,Pi.zero_apply]
    rw [(punctured σ e).surjective.forall]
    simp only [he]
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (punctured σ e)
  have hi := hm.setIntegral_preimage_emb φ.measurableEmbedding f (BoxTrace.cube _ 1)
  rw [hpre] at hi
  exact hi.symm

theorem times_punctured (σ : Fin (k+1) ≃ ↥S) (e : Fin (k+1)) (τ : ↥Sᶜ → ℝ)
    (a : ℝ) (u : Times k) :
    (fun i => collisionTimes (σ e) a τ
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (punctured σ e) u) (σ i)) =
      Fin.insertNth (α := fun _ => ℝ) e a (a • u) := by
  funext i
  by_cases h : i = e
  · simp [h,collisionTimes,(σ e).prop]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  have hn : (σ (e.succAbove j)).val ≠ (σ e).val :=
    fun he => h (σ.injective (Subtype.ext he))
  rw [collisionTimes,dite_eq_left (σ _).prop,dite_eq_right hn,Fin.insertNth_apply_succAbove]
  exact congrArg (a * ·) (MeasurableEquiv.piCongrLeft_apply_apply (punctured σ e)
    (β := fun _ => ℝ) u j)

theorem times_positive (e : ↥S) {a : ℝ} (ha : 0 < a) {τ : ↥Sᶜ → ℝ} (hτ : ∀ i, 0 < τ i)
    {u : ↥(S.erase e.val) → ℝ} (hu : u ∈ BoxTrace.cube _ 1) :
    ∀ i, 0 < collisionTimes e a τ u i := by
  intro i
  unfold collisionTimes
  split
  · split
    · exact ha
    · exact mul_pos ha (hu _ (Set.mem_univ _)).1
  · exact hτ _

theorem radial_rename (σ : Fin k ≃ ↥S) (F : Fin k → Times k → ℂ)
    (τ : ↥Sᶜ → ℝ) (a : ℝ) :
    (∑ e : ↥S, ∫ u in BoxTrace.cube (↥(S.erase e.val)) 1,
      (a : ℂ)^(S.card-1) * F (σ.symm e) (fun j => collisionTimes e a τ u (σ j))) =
    rimFlux F a := by
  rw [← Equiv.sum_comp σ]
  cases k with
  | zero => simp [rimFlux]
  | succ k =>
    have hs : S.card = k+1 := by simpa using Fintype.card_congr σ.symm
    rw [rimFlux]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [punctured_integral σ e]
    simp only [hs,Nat.add_sub_cancel,Equiv.symm_apply_apply,times_punctured]

namespace Diagram
variable (d : Diagram h t r s)

theorem radial_upper {a : ℝ} (ha : 0 < a) :
    rimFlux d.vector a = ∑ e, d.upper e a := by
  rw [rimFlux]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [upper,cube,setIntegral_cube_scale _ ha]
  apply setIntegral_congr_fun measurableSet_timeCube
  intro u hu
  dsimp only
  have hv : Fin.insertNth (α := fun _ => ℝ) e a (a • u) ∈ posTimes (d.m+1) :=
    insertNth_pos e ha fun i => mul_pos ha (hu i (Set.mem_univ _)).1
  rw [d.vector_eq e hv,
    Complex.real_smul,Complex.ofReal_pow]
  rfl

theorem radial_limit (hc : 0 < r+s) :
    Tendsto (rimFlux d.vector) (𝓝[>] 0) (𝓝 d.collision) := by
  have ht := (d.collapse hc).add
    (((d.kinetic_converges hc).small.const_mul ((-1 : ℂ)^d.positionDegree)))
  rw [mul_zero,add_zero] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  rw [anomaly,sub_add_cancel,d.radial_upper ha]
  rfl

end Diagram
end HTProof.Graph.Defect
end

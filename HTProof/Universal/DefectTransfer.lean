module

public import HTProof.Universal.DefectAverages

/-!
# Transfer of integrated jets to an orbit average

Section 7, U8(d). Any allowed word integrated along a diagonal
can be computed by differentiating the orbit integral at the origin.
The proof applies to marked and unmarked configurations and uses
compact support in only one position.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory FibreEnvelope
open scoped Classical
variable {n H T h t r s : ℕ} (D : Finset (Fin n))

def step (T : ℕ) (i : Fin n × Fin H) (c : ℂ) : Positions n H T :=
  Pi.single i.1 (Pi.single i.2 c,0)

theorem differentiate_step (l : List (Fin n × Fin H)) (f : Positions n H T → ℂ) :
    differentiate (step T) l f = positionWord l f := rfl

def velocity (h t r s : ℕ) (i : Fin n × Fin (h+r)) (c : ℂ) : Config D h t r s :=
  (projection D).choose (step (t+s) i c)

theorem velocity_step {i : Fin n × Fin (h+r)} (hi : Allowed D h r i) (c : ℂ) :
    merge D h t r s (velocity D h t r s i c) = step (t+s) i c := by
  obtain ⟨j,a⟩ := i
  have he : ∃ z, merge D h t r s z = step (t+s) (j,a) c := by
    revert hi
    refine Fin.addCases (fun b _ => ?_) (fun b hb => ?_) a
    · exact ⟨_,merge_tangent D j b c⟩
    · have hj : j ∉ D := fun hj => Nat.not_lt.mpr (Nat.le_add_right _ _) (hb hj)
      obtain ⟨w,hw⟩ := (outerVertex D).surjective ⟨j,Finset.mem_compl.mpr hj⟩
      have hv : (outerVertex D w).val = j := congrArg Subtype.val hw
      rw [← hv]
      exact ⟨_,merge_normal D w b c⟩
  obtain ⟨z,hz⟩ := he
  rw [velocity,← hz,(projection D).choose_spec z]

variable {D} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] [FiniteDimensional ℝ W] (O : Orbit D h t r s W)
  (μ : Measure W) [μ.IsAddHaarMeasure] {g : Positions n (h+r) (t+s) → ℂ}

theorem Orbit.average_jet (hg : Enveloped 1 g) {K : Set (Space (h+r) (t+s))}
    (hk : IsCompact K) (hz : ∀ x, x O.v ∉ K → g x = 0)
    (l : List (Fin n × Fin (h+r))) (hl : ∀ i ∈ l, Allowed D h r i) :
    (∫ z, positionWord l g (fun _ => O.e z) ∂μ) =
      differentiate (velocity D h t r s) l (O.average μ (g ∘ merge D h t r s)) 0 := by
  let A := (merge D h t r s).comp O.move
  let B := (ContinuousLinearMap.proj O.v).comp A
  have hi : Function.Injective (fun w => B (0,w)) := by
    have he : (fun w => B (0,w)) = O.e := by
      funext w
      change merge D h t r s (0 + O.ρ w) O.v = _
      rw [zero_add,O.shift]
    rw [he]
    exact O.inj
  have hf : Enveloped (fun x => Real.exp (-Space.esq (x O.v))) g := by
    simpa only [quad_pin,Pi.one_apply,div_one] using
      enveloped_of_support hg.1 (by simpa using hg.2) O.v hk hz (τ := 1) zero_lt_one
  have hb := FibreEnvelope.linear μ B zero_lt_one hi
  have hp : Enveloped (fun p => Real.exp (-1 * ‖B p‖^2)) (g ∘ A) := by
    refine (hf.comp_linear A).weaken (fun x => (Real.exp_pos _).le) (fun x => ?_)
    apply Real.exp_le_exp.mpr
    rw [neg_one_mul]
    exact neg_le_neg (Space.norm_sq_le_esq _)
  change _ = differentiate _ l (marginal μ (g ∘ A)) 0
  rw [word_marginal hb hp,differentiate_comp hg A _ (step (t+s)) l (by
    intro i hi c
    change merge D h t r s (velocity D h t r s i c + O.ρ 0) = _
    rw [map_zero,add_zero,velocity_step D (hl i hi)]),differentiate_step]
  unfold marginal
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have he : A (0,z) = fun _ => O.e z := by
    change merge D h t r s (0 + O.ρ z) = _
    rw [zero_add]
    exact funext (O.shift z)
  exact congrArg (positionWord l g) he.symm

end HTProof.Graph.Defect
end

module

public import HTProof.Universal.DefectAverages

/-!
# Derivatives of an average over common translations

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). An orbit (`Orbit`) is a vector
space of common translations of all vertices which preserve the defect. Examples are the
translations along the defect if there is a vertex on it, and all translations of the bulk
otherwise. The average of a function of the configurations is its integral over these translations
(`Orbit.average`).

Consider a word of holomorphic derivatives in the positions of the vertices, where a vertex on the
defect is differentiated only along the defect. The integral of this derivative of a function over
the configurations of the orbit, in which all vertices are at the same point, is obtained by
differentiating the average at the origin (`Orbit.average_jet`). The function must be smooth with
bounded derivatives, and it must vanish if the position of the vertex `v`, which is part of the
structure `Orbit`, is outside a compact set.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory FibreEnvelope
open scoped Classical
variable {n H T h t r s : ℕ} (D : Finset (Fin n))

/-- The positions in which the holomorphic coordinate `i.2` of the vertex `i.1` is `c` and all other
coordinates are zero. -/
def step (T : ℕ) (i : Fin n × Fin H) (c : ℂ) : Positions n H T :=
  Pi.single i.1 (Pi.single i.2 c,0)

/-- The repeated derivative along the directions `step` is the word `positionWord` of holomorphic
derivatives. -/
theorem differentiate_step (l : List (Fin n × Fin H)) (f : Positions n H T → ℂ) :
    differentiate (step T) l f = positionWord l f := rfl

/-- The configuration with the positions `step`, if there is one. This is the case if the vertex is
in the bulk or the direction is along the defect. -/
def velocity (h t r s : ℕ) (i : Fin n × Fin (h+r)) (c : ℂ) : Config D h t r s :=
  (projection D).choose (step (t+s) i c)

/-- For an allowed pair `i` of a vertex and a direction the configuration `velocity` has the
positions `step`. -/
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

/-- **Derivatives of an average.** The integral over the orbit of a word of allowed holomorphic
derivatives of `g`, with all vertices at the same point, is the derivative of the average of `g` at
the origin, along the corresponding directions in the space of the configurations. -/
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

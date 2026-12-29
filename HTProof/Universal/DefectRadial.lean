module

public import HTProof.Universal.DefectBoxes
public import HTProof.Universal.GraphMarkedDiagonal

/-!
# Integrals over the upper faces of a cube of times

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). For functions `F e` of `n`
Schwinger times, one for each index `e`, let `rimFlux F` be the function of `a > 0` which is the sum
over `e` of the integral of `F e` over the upper face `t_e = a` of the cube `(0, a]^n`. The union of
these faces is the *rim* in this name.

* `radial_inner`: let `S` be a set of edges of a graph, and fix the times of the other edges.
  Suppose that functions `V e`, for `e` in `S`, are a constant times functions `F` of the times of
  the edges in `S`. Then the sum of the integrals of `V e` over the faces where `t_e = a` is the
  largest time of the edges in `S` is this constant times `rimFlux F a`.
* `Diagram.radial_upper`: for the flux of a graph `rimFlux` is the sum of the integrals over its
  upper faces.
* `Diagram.radial_limit`: this sum tends to `Diagram.collision` for `a → 0`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory Filter Topology
open scoped Classical
variable {m k h t r s : ℕ} {S : Finset (Fin (m+1))}

/-- The sum over `e` of the integral of `F e` over the upper face `t_e = a` of the cube `(0, a]^n`.
The integral is written in the ratios `u` of the other times to `a`. The sum is zero for `n = 0`. -/
def rimFlux : {n : ℕ} → (Fin n → Times n → ℂ) → ℝ → ℂ
  | 0, _, _ => 0
  | n+1,F,a => ∑ e, ∫ u in timeCube n,
      (a : ℂ)^n * F e (Fin.insertNth (α := fun _ => ℝ) e a (a • u))

/-- A numbering `σ` of the elements of `S` gives a numbering of the elements of `S` other than
`σ e`. -/
def punctured (σ : Fin (k+1) ≃ ↥S) (e : Fin (k+1)) :
    Fin k ≃ ↥(S.erase (σ e).val) :=
  Equiv.ofBijective
    (fun j => ⟨(σ (e.succAbove j)).val,Finset.mem_erase.mpr ⟨
      fun he => Fin.succAbove_ne _ _ (σ.injective (Subtype.ext he)),(σ _).prop⟩⟩) (by
      constructor
      · intro i j h
        have hh : (σ (e.succAbove i)).val = (σ (e.succAbove j)).val :=
          congrArg (fun x : ↥(S.erase (σ e).val) => x.val) h
        exact Fin.succAbove_right_injective (σ.injective (Subtype.ext hh))
      · rintro ⟨i,hi⟩
        obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hi
        obtain ⟨j,hj⟩ := σ.surjective ⟨i,hs⟩
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ e from by
          intro h
          subst j
          exact hne (congrArg Subtype.val hj.symm))
        exact ⟨l,Subtype.ext (congrArg (fun v : ↥S => v.val) hj)⟩)

/-- The integral over the unit cube for the elements of `S` other than `σ e`, written in the
numbering `punctured σ e`. -/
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

/-- The times of the edges in `S` on the face where the time of `σ e` is `a`, in the numbering `σ`:
the time with the index `e` is `a`, and the others are `a` times the ratios `u`. -/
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

/-- The sum over the faces for the edges in `S`, in the numbering `σ`, is `rimFlux F a`. -/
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

/-- **The upper faces for a set `S` of edges.** Let the functions `V e`, for the edges `e` in `S`,
be `c` times functions `F` of the times of the edges in `S` alone, if the other edges have the times
`τ`. Then the sum of the integrals of `V e` over the faces where `t_e = a` is the largest time of
the edges in `S` is `c` times the integral of `F` over the upper faces of the cube. -/
theorem radial_inner (σ : Fin k ≃ ↥S) (V : Fin (m+1) → Times (m+1) → ℂ) (F : Fin k → Times k → ℂ)
    (c : ℂ) {τ : ↥Sᶜ → ℝ} (hτ : ∀ i, 0 < τ i)
    (hV : ∀ ν : Times (m+1), (∀ e, 0 < ν e) → (∀ j : ↥Sᶜ, ν j = τ j) →
      ∀ i, V (σ i) ν = c * F i (fun j => ν (σ j))) {a : ℝ} (ha : 0 < a) :
    (∑ e : ↥S, ∫ u in BoxTrace.cube (↥(S.erase e.val)) 1,
      (a : ℂ)^(S.card-1) * V e.val (collisionTimes e a τ u)) = c * rimFlux F a := by
  rw [← radial_rename σ F τ a,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun u hu => ?_
  have h := hV _ (collisionTimes_pos e ha hτ hu)
    (fun i => dite_eq_right (Finset.mem_compl.mp i.prop)) (σ.symm e)
  rw [σ.apply_symm_apply] at h
  rw [h,mul_left_comm]

namespace Diagram
variable (d : Diagram h t r s)

/-- For the flux of a graph `rimFlux` is the sum of the integrals over its upper faces. -/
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

/-- **The collision of all vertices.** The integral of the flux over the upper faces of the cube
`(0, a]` of the times tends to `Diagram.collision` for `a → 0`. -/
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

module

public import HTProof.Universal.Wall.SlopedFunctions
public import HTProof.Universal.Wall.JumpKernels

/-!
# Limits of the functions of the letters, and step functions

Layer U, for statement D13 of `SPEC.md`. The functions which multiply the test form of a graph are
sums of products of smooth functions and of functions `jump L` of the heights, with their slopes
(`SlopedFunctions.lean`). A sequence of such functions converges in the sense of `LeafLimit` if the
smooth factors converge in the sense of `LocalLimit`. This is stable under sums and products. An
example is given by the functions of the letters `P(∂) e` for a sequence of test functions of `e`
which converges (`LeafLimit.letters`).

Let `K` be a kernel whose integrals converge absolutely for all powers of the jump (`JumpRegular`).
Then its integral over the test form, multiplied by the functions of such a sequence, is continuous,
and so is the integral of the differential without the jumps at the wall (`LeafLimit.integral`).

A step function of the height `u`, which is constant on both sides of the wall, is the function of a
letter for `E = m + ½ j erf(u/√L)`, away from the wall. So the integrals converge absolutely also
for test forms with step functions (`JumpRegular.steps`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open MeasureTheory Filter Topology Graph
open scoped Classical

variable {n h t : ℕ} {L : ℝ}

/-! ### Convergence of functions with slopes -/

theorem IsSmooth.smul {n H T : ℕ} {Z : SlopedFunction n H T} (hZ : IsSmooth Z) (c : ℂ) :
    IsSmooth (c • Z) where
  bounded := hZ.bounded.const_mul c
  slope x i := by
    have h1 := Frame.deriv_mul_const (posFrame n H T) i
      (hZ.bounded.1.differentiable (by simp) x) c
    simp only [mul_comm _ c] at h1
    exact (congrArg (c * ·) (hZ.slope x i)).trans h1.symm

/-- **Convergence of functions with slopes.** The sequences are finite sums of products of a power
of the functions of leaves and of smooth functions which converge in the sense of `LocalLimit`. -/
inductive LeafLimit (L : ℝ) :
    (ℕ → SlopedFunction n (h+0) (t+1)) → SlopedFunction n (h+0) (t+1) → Prop
  | smooth (k : ℕ → ℕ) {S : ℕ → SlopedFunction n (h+0) (t+1)} {R : SlopedFunction n (h+0) (t+1)}
      (hS : ∀ i, IsSmooth (S i)) (hR : IsSmooth R)
      (hl : LocalLimit (fun i x => (S i x).fst) fun x => (R x).fst) :
      LeafLimit L (fun i => leavesAt L k * S i) (leavesAt L k * R)
  | add {Z Y : ℕ → SlopedFunction n (h+0) (t+1)} {Z' Y' : SlopedFunction n (h+0) (t+1)} :
      LeafLimit L Z Z' → LeafLimit L Y Y' → LeafLimit L (fun i => Z i + Y i) (Z' + Y')

namespace LeafLimit

variable {Z Y : ℕ → SlopedFunction n (h+0) (t+1)} {Z' Y' : SlopedFunction n (h+0) (t+1)}

theorem const {S : SlopedFunction n (h+0) (t+1)} (hS : IsSmooth S) :
    LeafLimit L (fun _ => S) S := by
  simpa only [leavesAt_zero, one_mul] using smooth (L := L) 0 (fun _ => hS) hS (.const hS.bounded)

theorem smul (hZ : LeafLimit L Z Z') (c : ℂ) : LeafLimit L (fun i => c • Z i) (c • Z') := by
  induction hZ with
  | smooth k hS hR hl =>
    simp only [← Algebra.mul_smul_comm]
    exact smooth k (fun i => (hS i).smul c) (hR.smul c) (hl.const_mul c)
  | add _ _ ih ih' => simpa only [smul_add] using ih.add ih'

theorem mul (hZ : LeafLimit L Z Z') (hY : LeafLimit L Y Y') :
    LeafLimit L (fun i => Z i * Y i) (Z' * Y') := by
  induction hZ with
  | smooth k hS hR hl =>
    induction hY with
    | smooth k' hS' hR' hl' =>
      simpa only [leavesAt_mul, mul_mul_mul_comm] using
        smooth (k + k') (fun i => (hS i).mul (hS' i)) (hR.mul hR') (hl.mul hl')
    | add _ _ ih ih' => simpa only [mul_add] using ih.add ih'
  | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'

theorem prod {ι : Type} (s : Finset ι) {Z : ι → ℕ → SlopedFunction n (h+0) (t+1)}
    {Z' : ι → SlopedFunction n (h+0) (t+1)} (hZ : ∀ i ∈ s, LeafLimit L (Z i) (Z' i)) :
    LeafLimit L (fun k => ∏ i ∈ s, Z i k) (∏ i ∈ s, Z' i) := by
  induction s using Finset.induction_on with
  | empty => exact const .one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hZ i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hZ j (Finset.mem_insert_of_mem hj))

/-- **The function of a letter** converges if the smooth functions `P(∂) E i` do. -/
theorem letter (v : Fin n) (j : ℂ) {E : ℕ → Space (h+0) (t+1) → ℂ} {E' : Space (h+0) (t+1) → ℂ}
    {P : MvPolynomial (Fin (h+0)) ℂ} (hE : LocalLimit (fun i => applyJet P (E i)) (applyJet P E')) :
    LeafLimit L (fun i => vertexFunction v (letterSloped L j (E i) P))
      (vertexFunction v (letterSloped L j E' P)) := by
  have h1 (E : Space (h+0) (t+1) → ℂ) : letterSloped (t := t) L 0 E P =
      withSlope (applyJet P E) (spaceSlope (applyJet P E)) := by
    refine funext fun x => TrivSqZeroExt.ext ?_ (funext fun i => ?_)
    · simp [letterSloped, withSlope_fst, letterWeight]
    · simp [letterSloped, withSlope_snd, letterSlope]
  have h2 := smooth (L := L) 0 (fun i => IsSmooth.vertexFunction v (hE.each i))
    (.vertexFunction v hE.last)
    ((hE.comp_linear (positionOf v)).congr (fun _ _ => vertexFunction_fst _ _ _)
      fun _ => vertexFunction_fst _ _ _)
  have h3 := smooth (n := n) (h := h) (t := t) (L := L) (moreLeaves 0 v) (fun _ => .one) .one
    (.const (.const 1))
  simp only [leavesAt_zero, one_mul, ← h1, leavesAt_more, mul_one] at h2 h3
  simpa only [letterSloped_add L j, map_add, map_smul] using
    h2.add (h3.smul (MvPolynomial.constantCoeff P * j))

/-- **The product of the functions of the letters** at all vertices. -/
theorem letters (j : ℂ) {E : ℕ → Space (h+0) (t+1) → ℂ} {E' : Space (h+0) (t+1) → ℂ}
    (hE : LocalLimit E E') (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) :
    LeafLimit L (fun i => lettersAt (n := n) L j (E i) S) (lettersAt L j E' S) := by
  refine prod _ fun v _ => ?_
  induction S v with
  | nil => exact const .one
  | cons P S ih =>
    simpa only [List.map_cons, List.prod_cons] using (letter v j (hE.applyJet P)).mul ih

end LeafLimit

/-! ### The integrals -/

section Integrals

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] {p : E →L[ℝ] (Fin n → Space (h+0) (t+1))}
  {K : (Fin N → ℝ) → E → Grassmann (PosDir n (h+0) (t+1)) →ₗ[ℂ] ℂ} {a : TestForm n (h+0) (t+1)}

/-- **The integrals are continuous** in the functions which multiply the test form. -/
theorem LeafLimit.integral {Z : ℕ → SlopedFunction n (h+0) (t+1)}
    {Z' : SlopedFunction n (h+0) (t+1)} (hZ : LeafLimit L Z Z') (hK : JumpRegular L p K)
    (hL : 0 < L) (ha : IsTestData a) :
    let F Y := onForms Y (withDifferential a)
    (Integrates L p K (F Z').1 ∧ Integrates L p K (F Z').2) ∧
      (∀ i, Integrates L p K (F (Z i)).1 ∧ Integrates L p K (F (Z i)).2) ∧
      Tendsto (fun i => timeIntegral L p K (F (Z i)).1) atTop (𝓝 (timeIntegral L p K (F Z').1)) ∧
        Tendsto (fun i => timeIntegral L p K (F (Z i)).2) atTop
          (𝓝 (timeIntegral L p K (F Z').2)) := by
  induction hZ with
  | smooth k hS hR hl =>
    have h1 {S : SlopedFunction n (h+0) (t+1)} (hS : IsSmooth S) :
        onForms (leavesAt L k * S) (withDifferential a) = (jumpMap L k n fun x => (S x).fst • a x,
          jumpDifferential L k n fun x => (S x).fst • a x) := by
      rw [map_mul, mul_apply_eq_comp, (hS.onForms ha).2, onForms_leaves]
    have h2 {S : SlopedFunction n (h+0) (t+1)} (hS : IsSmooth S) := (hS.onForms ha).1
    simp only [h1 hR, h1 (hS _)]
    exact ⟨⟨hK.jump k (h2 hR), (hK.jump_d hL k (h2 hR)).1⟩,
      fun i => ⟨hK.jump k (h2 (hS i)), (hK.jump_d hL k (h2 (hS i))).1⟩, hK.limit hL k ha hl,
        hK.limit_d hL k ha hl⟩
  | add _ _ ih ih' =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add] at ih ih' ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨h1', h2', h3', h4'⟩ := ih'
    refine ⟨⟨(h1.1.add h1'.1).1, (h1.2.add h1'.2).1⟩,
      fun i => ⟨((h2 i).1.add (h2' i).1).1, ((h2 i).2.add (h2' i).2).1⟩, ?_, ?_⟩
    · rw [(h1.1.add h1'.1).2]
      exact (h3.add h3').congr fun i => ((h2 i).1.add (h2' i).1).2.symm
    · rw [(h1.2.add h1'.2).2]
      exact (h4.add h4').congr fun i => ((h2 i).2.add (h2' i).2).2.symm

/-! ### Step functions -/

/-- The vertices in `D` are at height zero, and almost everywhere the others are not. -/
structure OnWall (p : E →L[ℝ] (Fin n → Space (h+0) (t+1))) (D : Finset (Fin n)) : Prop where
  zero : ∀ v ∈ D, ∀ z, height (p z v) = 0
  ne_zero : ∀ v ∉ D, ∀ᵐ z, height (p z v) ≠ 0

/-- **The integrals with step functions converge absolutely.** -/
theorem JumpRegular.steps (hK : JumpRegular L p K) (hL : 0 < L) {D : Finset (Fin n)}
    (hD : OnWall p D) (s : Steps) (ha : IsTestData a) :
    Integrates L p K (stepMap s n a) ∧ Integrates L p K (stepDifferential s n a) := by
  let m (v : ℕ) : ℂ := if v ∈ D.map Fin.valEmbedding then s v false else (s v true + s v false)/2
  let c (v : ℕ) : ℂ := if v ∈ D.map Fin.valEmbedding then 0 else s v true - s v false
  let Z (v : ℕ) := letterSloped (h := h) (t := t) L (c v) (plateauLimit L (c v) (m v)) 1
  have h1 : LeafLimit L (fun _ => ∏ v : Fin n, vertexFunction v (Z v))
      (∏ v : Fin n, vertexFunction v (Z v)) :=
    .prod _ fun v _ => .letter v (c v) (.const ((plateau_limit hL (c v) (m v)).applyJet 1).last)
  have h2 := (h1.integral hK hL ha).1
  have h3 (v x) : (Z v x).fst = stepValue (c v) (m v) x := by
    refine (letterWeight_plateauLimit (c v) (m v) hL 1 x).trans ?_
    rw [map_one, one_mul]
  have h4 : (fun v x => (Z v x).snd) = 0 := funext fun v => funext fun x => funext fun i =>
    letterSlope_plateauLimit (c v) (m v) hL 1 x i
  simp only [onForms_vertices, h4, h3] at h2
  have h5 : ∀ᵐ z, ∀ v : Fin n, stepValue (c v) (m v) (p z v) = s.weight v (p z v) := by
    refine ae_all_iff.mpr fun v => ?_
    have h6 : (v : ℕ) ∈ D.map Fin.valEmbedding ↔ v ∈ D := Finset.mem_map' _
    by_cases hv : v ∈ D
    · refine .of_forall fun z => ?_
      simp only [Steps.weight, stepValue, c, m, h6, hv, ite_true, hD.zero v hv z, lt_irrefl,
        decide_false, zero_mul, zero_div, add_zero]
    · filter_upwards [hD.ne_zero v hv] with z hz
      simp only [Steps.weight, stepValue, c, m, h6, hv, ite_false]
      rcases lt_or_gt_of_ne hz with h1 | h1
      · rw [decide_eq_false (not_lt.mpr h1.le), sign_neg h1, SignType.coe_neg_one]
        push_cast
        ring
      · rw [decide_eq_true h1, sign_pos h1, SignType.coe_one]
        push_cast
        ring
  exact ⟨h2.1.congr (h5.mono fun z hz => by simp only [stepMap, weightMap, hz]),
    h2.2.congr (h5.mono fun z hz => by simp only [stepDifferential, weightDifferential, hz])⟩

end Integrals

end HTProof
end

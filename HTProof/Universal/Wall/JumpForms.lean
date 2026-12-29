module

public import HTProof.Universal.AmplitudeRules
public import HTProof.Universal.HeatMajorant
public import HTProof.Universal.Wall.HeightFunctions
public import HTProof.Universal.Wall.Leaf

/-!
# Test forms with powers of the jump

Layer U, for statement D13 of `SPEC.md`. The form `jumpMap L k a` is the test form `a` times the
function `jump L` of the height of each vertex `v`, with the power `k v`. The form
`jumpDifferential L k a` is its differential without the jumps at the wall: the differential of `a`
times these functions, and for every vertex `w` the form with one function less at `w` and with the
one-form `jumpSlope L u du` in front, where `u` is the height of `w` (`jumpDifferential_eq`).

`jumpAt L v` multiplies a form with one more function at the vertex `v`, and `slopeAt L v` with the
one-form at `v`. The rules for one more leaf are `jumpMap_more` and `jumpDifferential_more`. For the
graph with a leaf the forms are the same, independent of the position of the new vertex
(`jumpMap_leaf`, `jumpDifferential_leaf`).
-/

@[expose] public section
noncomputable section

namespace HTProof

/-- One leaf less at the vertex `v`. -/
def lessLeaves (k : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := Function.update k v (k v - 1)

theorem moreLeaves_less {k : ℕ → ℕ} {v : ℕ} (hv : k v ≠ 0) :
    moreLeaves (lessLeaves k v) v = k := by
  rw [moreLeaves, lessLeaves, Function.update_self, Function.update_idem,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hv), Function.update_eq_self]

theorem lessLeaves_more (k : ℕ → ℕ) (v : ℕ) : lessLeaves (moreLeaves k v) v = k := by
  rw [moreLeaves, lessLeaves, Function.update_self, Function.update_idem, Nat.add_sub_cancel,
    Function.update_eq_self]

theorem lessLeaves_more_of_ne (k : ℕ → ℕ) {v w : ℕ} (h : w ≠ v) :
    lessLeaves (moreLeaves k v) w = moreLeaves (lessLeaves k w) v := by
  simp only [moreLeaves, lessLeaves, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

theorem lessLeaves_shift (k : ℕ → ℕ) (v : ℕ) :
    lessLeaves (shiftLeaves k) (v+1) = shiftLeaves (lessLeaves k v) := by
  funext w
  cases w with
  | zero => exact Function.update_of_ne (Nat.succ_ne_zero v).symm _ _
  | succ w =>
    simp only [lessLeaves, shiftLeaves, Function.update_apply, Nat.succ_inj]

/-- The number of all leaves after one of them was moved into the graph. -/
theorem sum_lessLeaves {n : ℕ} {k : ℕ → ℕ} {v : Fin n} (hv : k v ≠ 0) :
    ∑ w : Fin (n+1), shiftLeaves (lessLeaves k v) w + 1 = ∑ w : Fin n, k w := by
  have h1 : ∑ w : Fin (n+1), shiftLeaves (lessLeaves k v) w = ∑ w : Fin n, lessLeaves k v w := by
    rw [Fin.sum_univ_succ]
    simp [shiftLeaves]
  have h2 (w : Fin n) (hw : w ∈ Finset.univ.erase v) : lessLeaves k v w = k w :=
    Function.update_of_ne (fun he => Finset.ne_of_mem_erase hw (Fin.ext he)) _ _
  rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun w : Fin n => k w) (Finset.mem_univ v),
    Finset.sum_congr rfl h2, lessLeaves, Function.update_self]
  omega

namespace Graph.Defect.Intrinsic.WallLeaf
open Grassmann
open scoped Classical

variable {n h t : ℕ} (L : ℝ) (k : ℕ → ℕ) (v : Fin n) (a b : TestForm n (h+0) (t+1))

/-- The direction normal to the wall of the position of the vertex `v`. -/
def heightDir (h t : ℕ) (v : Fin n) : PosDir n (h+0) (t+1) := toLex (v, toLex (.inr (Fin.last t)))

/-- The test form times the function `jump` of the height of the vertex `v`. -/
def jumpAt (L : ℝ) (v : Fin n) (b : TestForm n (h+0) (t+1)) : TestForm n (h+0) (t+1) :=
  fun x => (jump L (height (x v)) : ℂ) • b x

/-- The test form with the one-form `jumpSlope L u du` in front of it, where `u` is the height of
the vertex `v`. -/
def slopeAt (L : ℝ) (v : Fin n) (b : TestForm n (h+0) (t+1)) : TestForm n (h+0) (t+1) :=
  fun x => (jumpSlope L (height (x v)) : ℂ) • (θ (heightDir h t v) * b x)

theorem jumpMap_apply (x : Fin n → Space (h+0) (t+1)) :
    jumpMap L k n a x = (∏ w : Fin n, (jump L (height (x w)) : ℂ) ^ k w) • a x := rfl

/-- The product of powers with another power at the vertex `v`. -/
theorem prod_update (J : Fin n → ℂ) (c : ℕ) : ∏ w : Fin n, J w ^ Function.update k v c w =
    J v ^ c * ∏ w ∈ Finset.univ.erase v, J w ^ k w := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Function.update_self]
  refine congrArg _ (Finset.prod_congr rfl fun w hw => ?_)
  rw [Function.update_of_ne fun h => Finset.ne_of_mem_erase hw (Fin.ext h)]

/-- **One more leaf** at the vertex `v`. -/
theorem jumpMap_more : jumpMap L (moreLeaves k v) n a = jumpAt L v (jumpMap L k n a) := by
  funext x
  rw [jumpAt, jumpMap_apply, jumpMap_apply, smul_smul, moreLeaves, prod_update, pow_succ',
    mul_assoc, Finset.mul_prod_erase Finset.univ (fun w : Fin n =>
      (jump L (height (x w)) : ℂ) ^ k w) (Finset.mem_univ v)]

theorem slopeAt_jumpMap : slopeAt L v (jumpMap L k n a) = jumpMap L k n (slopeAt L v a) := by
  funext x
  rw [slopeAt, jumpMap_apply, mul_smul_comm, smul_comm]
  rfl

theorem slopeAt_jumpAt (w : Fin n) : slopeAt L w (jumpAt L v b) = jumpAt L v (slopeAt L w b) := by
  funext x
  rw [slopeAt, jumpAt, mul_smul_comm, smul_comm]
  rfl

variable {a} in
/-- The one-form of a leaf in front of a test form gives a test form. -/
theorem slopeAt_test {L : ℝ} (hL : 0 < L) (ha : IsTestData a) : IsTestData (slopeAt L v a) := by
  rw [show slopeAt L v a = weightTest (fun x => θ (heightDir h t v) * a x) fun x =>
    (jumpSlope L (height (x v)) : ℂ) from rfl]
  exact test_weight (test_leftTheta ha _)
    ((bounded_height (bounded_jumpSlope hL)).comp_linear (positionOf v)).enveloped

/-- **The differential without the jumps at the wall.** -/
theorem jumpDifferential_eq : jumpDifferential L k n a =
    jumpMap L k n (Form.d (posFrame n (h+0) (t+1)) a) +
      ∑ w : Fin n, (k w : ℂ) • slopeAt L w (jumpMap L (lessLeaves k w) n a) := by
  funext x
  rw [Pi.add_apply, Finset.sum_apply, jumpDifferential, weightDifferential]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w _ => ?_)
  rw [Finset.sum_eq_single (toLex (.inr (Fin.last t)))
    (fun i _ hi => by rw [ite_eq_right hi, zero_smul]) (by simp), ite_eq_left rfl, Pi.smul_apply,
    slopeAt, jumpMap_apply, lessLeaves, prod_update, mul_smul_comm, smul_mul_assoc]
  simp only [smul_smul]
  refine congrArg (· • _) ?_
  ring

/-- **The differential for one more leaf** at the vertex `v`. -/
theorem jumpDifferential_more : jumpDifferential L (moreLeaves k v) n a =
    slopeAt L v (jumpMap L k n a) + jumpAt L v (jumpDifferential L k n a) := by
  have h1 (w : Fin n) : (moreLeaves k v w : ℂ) • slopeAt L w (jumpMap L
      (lessLeaves (moreLeaves k v) w) n a) = (if w = v then slopeAt L v (jumpMap L k n a) else 0) +
        (k w : ℂ) • jumpAt L v (slopeAt L w (jumpMap L (lessLeaves k w) n a)) := by
    by_cases hw : w = v
    · subst hw
      rw [lessLeaves_more, ite_eq_left rfl, moreLeaves, Function.update_self]
      rcases eq_or_ne (k w) 0 with h0 | h0
      · simp [h0]
      · rw [← slopeAt_jumpAt, ← jumpMap_more, moreLeaves_less h0, Nat.cast_succ, add_smul, one_smul]
        exact add_comm _ _
    · have hw' : (w : ℕ) ≠ v := fun h => hw (Fin.ext h)
      rw [lessLeaves_more_of_ne k hw', jumpMap_more, slopeAt_jumpAt, ite_eq_right hw, zero_add,
        moreLeaves, Function.update_of_ne hw']
  rw [jumpDifferential_eq, jumpDifferential_eq, Finset.sum_congr rfl fun w _ => h1 w,
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ v), jumpMap_more]
  funext x
  simp only [jumpAt, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add, Finset.smul_sum]
  rw [add_left_comm]
  exact congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun w _ => smul_comm _ _ _))

/-- **The functions of the leaves for the graph with a leaf.** -/
theorem jumpMap_leaf :
    jumpMap L (shiftLeaves k) (n+1) (leafForm a) = leafForm (jumpMap L k n a) := by
  funext x
  rw [jumpMap_apply, leafForm, leafForm, jumpMap_apply, Fin.prod_univ_succ, map_smul]
  simp only [shiftLeaves, Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
  rfl

variable {a} in
theorem jumpDifferential_leaf (ha : IsTestData a) :
    jumpDifferential L (shiftLeaves k) (n+1) (leafForm a) =
      leafForm (jumpDifferential L k n a) := by
  have h1 (w : Fin n) (b : TestForm n (h+0) (t+1)) :
      slopeAt L w.succ (leafForm b) = leafForm (slopeAt L w b) := by
    funext x
    rw [slopeAt, leafForm, leafForm, slopeAt, map_smul, map_mul, ext_θ leafDir.injective]
    rfl
  rw [jumpDifferential_eq, d_leafForm ha, jumpMap_leaf, Fin.sum_univ_succ, jumpDifferential_eq]
  simp only [Fin.val_zero, Fin.val_succ, lessLeaves_shift, jumpMap_leaf, h1, shiftLeaves,
    Nat.cast_zero, zero_smul, zero_add]
  funext x
  simp only [leafForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul]

end Graph.Defect.Intrinsic.WallLeaf
end HTProof
end

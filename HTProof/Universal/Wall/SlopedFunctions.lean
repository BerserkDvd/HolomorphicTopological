module

public import HTProof.Universal.Wall.SmoothLetters
public import HTProof.Universal.Wall.WeightForms
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Functions of the positions together with their slopes

Layer U, for statement D13 of `SPEC.md`. The test form of a graph is multiplied by functions of the
positions of the vertices. In its differential each of these functions has a slope, a one-form. For
a smooth function this is its differential. For the function `jump L` of the height, which has a
jump at the wall, it is the derivative away from the wall (`jumpSloped`).

A function `u` with its slope `s` is a function `u + s` with values in the square zero extension of
the numbers by the one-forms (`SlopedFunction`). So the product of functions has the slope of
Leibniz's rule. The algebra of these functions acts on the pairs `(b, b')` of forms, where `b'`
stands for the differential of `b`: the function `u + s` gives `(u b, u b' + s b)` (`onForms`).

* A smooth function can be moved into the test form (`IsSmooth.onForms`).
* The forms `jumpMap` and `jumpDifferential` for `k v` leaves at each vertex `v` are the action of
  the product of the powers of `jumpSloped` (`onForms_leaves`). The forms `lettersMap` and
  `lettersDifferential` are the action of the product of the functions of the letters
  (`onForms_letters`).
* A letter is the sum of its function without a jump, which is smooth, and of a multiple of the
  function of a leaf (`letterSloped_add`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann
open scoped Classical

/-- A number with a one-form in the directions `I`. The product of two one-forms is zero. -/
abbrev Sloped (I : Type) := TrivSqZeroExt ℂ (I → ℂ)

/-- The function `u` with the slope `s`. -/
def withSlope {E I : Type} (u : E → ℂ) (s : E → I → ℂ) : E → Sloped I := fun x => (u x, s x)

theorem withSlope_fst {E I : Type} (u : E → ℂ) (s : E → I → ℂ) (x : E) :
    (withSlope u s x).fst = u x := rfl

theorem withSlope_snd {E I : Type} (u : E → ℂ) (s : E → I → ℂ) (x : E) :
    (withSlope u s x).snd = s x := rfl

variable {n H T : ℕ}

/-- A function of the positions of `n` vertices with its slope. -/
abbrev SlopedFunction (n H T : ℕ) := (Fin n → Space H T) → Sloped (PosDir n H T)

/-- A form together with its differential. -/
def withDifferential (b : TestForm n H T) : TestForm n H T × TestForm n H T :=
  (b, Form.d (posFrame n H T) b)

/-- **The action on a form and its differential.** -/
def onForms : SlopedFunction n H T →ₐ[ℂ] Module.End ℂ (TestForm n H T × TestForm n H T) :=
  AlgHom.ofLinearMap
    (LinearMap.mk₂ ℂ (fun Z p => (fun x => (Z x).fst • p.1 x,
        fun x => (Z x).fst • p.2 x + (∑ i, (Z x).snd i • θ i) * p.1 x))
      (fun Z Y p => Prod.ext (funext fun x => by simp [add_smul]) (funext fun x => by
        simp only [Pi.add_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul,
          Finset.sum_add_distrib, add_mul, Prod.snd_add]
        abel))
      (fun c Z p => Prod.ext (funext fun x => by simp [mul_smul]) (funext fun x => by
        simp only [Pi.smul_apply, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_assoc,
          ← Finset.smul_sum, smul_mul_assoc, Prod.smul_snd, smul_add]))
      (fun Z p q => Prod.ext (funext fun x => by simp) (funext fun x => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, mul_add]
        abel))
      (fun c Z p => Prod.ext (funext fun x => by simp [smul_comm c]) (funext fun x => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_comm _ c, mul_smul_comm,
          smul_add])))
    (LinearMap.ext fun p => Prod.ext (funext fun x => by simp) (funext fun x => by simp))
    fun Z Y => LinearMap.ext fun p => Prod.ext (funext fun x => by simp [mul_smul])
      (funext fun x => by
        have h1 : ∑ i, (Z x * Y x).snd i • θ i =
            (Z x).fst • ∑ i, (Y x).snd i • θ i + (Y x).fst • ∑ i, (Z x).snd i • θ i := by
          simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply, add_smul,
            Finset.sum_add_distrib, Finset.smul_sum, smul_assoc]
        simp only [LinearMap.mk₂_apply, mul_apply_eq_comp, Pi.mul_apply, h1, TrivSqZeroExt.fst_mul,
          mul_smul, add_mul, smul_mul_assoc, smul_add, mul_smul_comm, add_assoc])

theorem onForms_apply (Z : SlopedFunction n H T) (p : TestForm n H T × TestForm n H T) :
    onForms Z p = (fun x => (Z x).fst • p.1 x,
      fun x => (Z x).fst • p.2 x + (∑ i, (Z x).snd i • θ i) * p.1 x) := rfl

/-! ### Functions of the position of one vertex -/

/-- A one-form in the directions of one position, at the vertex `v`. -/
def slopedAt (v : Fin n) : Sloped (Fin H ⊕ₗ Fin T) →ₐ[ℂ] Sloped (PosDir n H T) :=
  TrivSqZeroExt.map (LinearMap.pi fun j => if (ofLex j).1 = v then LinearMap.proj (ofLex j).2
    else 0)

/-- A function of one position, as a function of the position of the vertex `v`. -/
def vertexFunction (v : Fin n) :
    (Space H T → Sloped (Fin H ⊕ₗ Fin T)) →ₐ[ℂ] SlopedFunction n H T :=
  AlgHom.pi fun x => (slopedAt v).comp (Pi.evalAlgHom ℂ _ (x v))

theorem vertexFunction_fst (v : Fin n) (Z : Space H T → Sloped (Fin H ⊕ₗ Fin T))
    (x : Fin n → Space H T) : (vertexFunction v Z x).fst = (Z (x v)).fst :=
  TrivSqZeroExt.fst_map _ _

theorem vertexFunction_snd (v : Fin n) (Z : Space H T → Sloped (Fin H ⊕ₗ Fin T))
    (x : Fin n → Space H T) (j : PosDir n H T) :
    (vertexFunction v Z x).snd j = if (ofLex j).1 = v then (Z (x v)).snd (ofLex j).2 else 0 := by
  change (slopedAt v (Z (x v))).snd j = _
  rw [slopedAt, TrivSqZeroExt.snd_map, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem vertices_fst (Z : ℕ → Space H T → Sloped (Fin H ⊕ₗ Fin T)) (x : Fin n → Space H T) :
    ((∏ v : Fin n, vertexFunction v (Z v)) x).fst = ∏ v : Fin n, (Z v (x v)).fst := by
  rw [Finset.prod_apply]
  refine (map_prod (TrivSqZeroExt.fstHom ℂ ℂ (PosDir n H T → ℂ)) _ _).trans ?_
  exact Finset.prod_congr rfl fun v _ => vertexFunction_fst v _ x

/-- The forms `weightMap` and `weightDifferential` are the action of the product of functions of the
positions of the vertices. -/
theorem onForms_vertices (Z : ℕ → Space H T → Sloped (Fin H ⊕ₗ Fin T)) (b : TestForm n H T) :
    onForms (∏ v : Fin n, vertexFunction v (Z v)) (withDifferential b) =
      (weightMap (fun v x => (Z v x).fst) n b,
        weightDifferential (fun v x => (Z v x).fst) (fun v x => (Z v x).snd) n b) := by
  have h1 (s : Finset (Fin n)) : onForms (∏ v ∈ s, vertexFunction v (Z v))
      (withDifferential b) = (fun x => (∏ v ∈ s, (Z v (x v)).fst) • b x, fun x =>
        (∏ v ∈ s, (Z v (x v)).fst) • Form.d (posFrame n H T) b x + ∑ v ∈ s,
          (∏ w ∈ s.erase v, (Z w (x w)).fst) •
            ((∑ i, (Z v (x v)).snd i • θ (toLex (v, i))) * b x)) := by
    induction s using Finset.induction_on with
    | empty => simp [withDifferential]
    | insert v s hv ih =>
      have h2 (x : Fin n → Space H T) : ∑ j, (vertexFunction v (Z v) x).snd j • θ j =
          ∑ i, (Z v (x v)).snd i • θ (toLex (v, i)) := by
        simp only [vertexFunction_snd]
        rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem v
          (Finset.mem_univ v) fun w _ hw => Finset.sum_eq_zero fun i _ => ?_]
        · exact Finset.sum_congr rfl fun i _ => by rw [ofLex_toLex, ite_eq_left rfl]
        · rw [ofLex_toLex, ite_eq_right hw, zero_smul]
      rw [Finset.prod_insert hv, map_mul, mul_apply_eq_comp, ih, onForms_apply]
      simp only [vertexFunction_fst, h2, Finset.prod_insert hv, mul_smul, Finset.sum_insert hv,
        Finset.erase_insert hv, smul_add, Finset.smul_sum, mul_smul_comm, add_assoc]
      refine congrArg (Prod.mk _) (funext fun x => congrArg _ ((add_comm _ _).trans
        (congrArg _ (Finset.sum_congr rfl fun w hw => ?_))))
      have h3 : v ≠ w := fun h => hv (h ▸ hw)
      rw [Finset.erase_insert_of_ne h3, Finset.prod_insert fun h => hv (Finset.mem_of_mem_erase h),
        mul_smul]
  exact h1 Finset.univ

/-! ### Smooth functions -/

/-- A smooth function with bounded derivatives, whose slope is its differential. -/
structure IsSmooth (Z : SlopedFunction n H T) : Prop where
  bounded : BoundedDerivs fun x => (Z x).fst
  slope : ∀ x i, (Z x).snd i = (posFrame n H T).deriv i (fun x => (Z x).fst) x

namespace IsSmooth

theorem one : IsSmooth (1 : SlopedFunction n H T) :=
  ⟨.const 1, fun x i => (Frame.deriv_const _ i 1 x).symm⟩

variable {Z Y : SlopedFunction n H T}

theorem mul (hZ : IsSmooth Z) (hY : IsSmooth Y) : IsSmooth (Z * Y) where
  bounded := hZ.bounded.mul hY.bounded
  slope x i := by
    refine Eq.trans ?_ (Frame.deriv_mul _ i (hZ.bounded.1.differentiable (by simp) x)
      (hY.bounded.1.differentiable (by simp) x)).symm
    rw [Pi.mul_apply, TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hZ.slope, hY.slope, add_comm, mul_comm (Y x).fst]

theorem prod {ι : Type} (s : Finset ι) {Z : ι → SlopedFunction n H T}
    (h : ∀ i ∈ s, IsSmooth (Z i)) : IsSmooth (∏ i ∈ s, Z i) :=
  Finset.prod_induction _ IsSmooth (fun _ _ => mul) one h

theorem list_prod {l : List (SlopedFunction n H T)} (h : ∀ Z ∈ l, IsSmooth Z) :
    IsSmooth l.prod := by
  induction l with
  | nil => exact one
  | cons Z l ih =>
    rw [List.prod_cons]
    exact (h Z List.mem_cons_self).mul (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

/-- A smooth function of the position of one vertex. -/
theorem vertexFunction (v : Fin n) {f : Space H T → ℂ} (hf : BoundedDerivs f) :
    IsSmooth (HTProof.vertexFunction v (withSlope f (spaceSlope f))) where
  bounded := by
    simp only [vertexFunction_fst, withSlope_fst]
    exact hf.comp_linear (positionOf v)
  slope x j := by
    simp only [vertexFunction_fst, vertexFunction_snd, withSlope_fst, withSlope_snd]
    have h1 := (hf.1.differentiable (by simp) (x v)).hasFDerivAt.comp x
      (positionOf (H := H) (T := T) v).hasFDerivAt
    refine Eq.trans ?_ (Frame.deriv_of_hasFDerivAt _ _ h1).symm
    obtain ⟨⟨w, i⟩, rfl⟩ := toLex.surjective j
    by_cases hw : w = v
    · subst hw
      simp [posFrame, spaceSlope]
    · simp [posFrame, hw]

/-- **A smooth function can be moved into the test form.** -/
theorem onForms (hZ : IsSmooth Z) {b : TestForm n H T} (hb : IsTestData b) :
    IsTestData (fun x => (Z x).fst • b x) ∧ HTProof.onForms Z (withDifferential b) =
      withDifferential fun x => (Z x).fst • b x := by
  refine ⟨Graph.test_weight hb hZ.bounded.enveloped, Prod.ext rfl (funext fun x => ?_)⟩
  have h1 := hZ.bounded.1.differentiable (by simp) x
  have h2 : (fun x => (Z x).fst • b x) = Form.ofFun (fun x => (Z x).fst) * b :=
    funext fun x => Algebra.smul_def _ _
  change _ = Form.d (posFrame n H T) (fun x => (Z x).fst • b x) x
  rw [h2, Form.d_ofFun_mul _ h1 fun I => (hb.1 I).differentiable (by simp) x, Form.d_ofFun _ h1,
    add_comm, onForms_apply]
  simp only [hZ.slope, withDifferential]

end IsSmooth

/-! ### Leaves and letters -/

variable {h t : ℕ} (L : ℝ)

/-- The function `jump L` of the height with its slope away from the wall. -/
def jumpSloped : Space (h+0) (t+1) → Sloped (Fin (h+0) ⊕ₗ Fin (t+1)) :=
  withSlope (fun x => (jump L (height x) : ℂ)) fun x i =>
    if i = toLex (.inr (Fin.last t)) then (jumpSlope L (height x) : ℂ) else 0

/-- The function of the leaves, if there are `k v` leaves at each vertex `v`. -/
def leavesAt (k : ℕ → ℕ) : SlopedFunction n (h+0) (t+1) :=
  ∏ v : Fin n, vertexFunction v (jumpSloped L) ^ k v

theorem leavesAt_zero : leavesAt (n := n) (h := h) (t := t) L 0 = 1 := by simp [leavesAt]

/-- One more leaf at the vertex `v`. -/
theorem leavesAt_more (k : ℕ → ℕ) (v : Fin n) : leavesAt (h := h) (t := t) L (moreLeaves k v) =
    leavesAt L k * vertexFunction v (jumpSloped L) := by
  rw [leavesAt, leavesAt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun w : Fin n => vertexFunction w (jumpSloped L) ^ k w)
      (Finset.mem_univ v), Finset.prod_congr rfl fun w hw => by
        rw [moreLeaves, Function.update_of_ne fun h => Finset.ne_of_mem_erase hw (Fin.ext h)],
    moreLeaves, Function.update_self, pow_succ]
  ring

theorem leavesAt_mul (k k' : ℕ → ℕ) : leavesAt (n := n) (h := h) (t := t) L (k + k') =
    leavesAt L k * leavesAt L k' := by
  simp only [leavesAt, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- **The forms for the leaves**: `jumpMap` and `jumpDifferential`. -/
theorem onForms_leaves (k : ℕ → ℕ) (b : TestForm n (h+0) (t+1)) :
    onForms (leavesAt L k) (withDifferential b) =
      (jumpMap L k n b, jumpDifferential L k n b) := by
  have h1 : leavesAt (n := n) (h := h) (t := t) L k =
      ∏ v : Fin n, vertexFunction v (jumpSloped L ^ k v) := by simp only [leavesAt, map_pow]
  rw [h1]
  refine (onForms_vertices (fun v => jumpSloped L ^ k v) b).trans ?_
  have h2 : (fun (v : ℕ) (y : Space (h+0) (t+1)) => ((jumpSloped L ^ k v) y).snd) = fun v y i =>
      if i = toLex (.inr (Fin.last t)) then
        k v * ((jump L (height y) : ℂ))^(k v - 1) * (jumpSlope L (height y) : ℂ) else 0 := by
    funext v y i
    rw [Pi.pow_apply, TrivSqZeroExt.snd_pow, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul,
      smul_eq_mul, Nat.pred_eq_sub_one, jumpSloped, withSlope_fst, withSlope_snd]
    split_ifs <;> ring
  rw [h2]
  simp only [Pi.pow_apply, TrivSqZeroExt.fst_pow]
  rfl

variable (j : ℂ) (E : Space (h+0) (t+1) → ℂ)

/-- The function of a letter `P(∂) e` with its slope. -/
def letterSloped (P : MvPolynomial (Fin (h+0)) ℂ) :
    Space (h+0) (t+1) → Sloped (Fin (h+0) ⊕ₗ Fin (t+1)) :=
  withSlope (letterWeight L j E P) (letterSlope L j E P)

/-- **A letter is the sum of its value on `E` and of a leaf.** -/
theorem letterSloped_add (P : MvPolynomial (Fin (h+0)) ℂ) : letterSloped (t := t) L j E P =
    letterSloped L 0 E P + (MvPolynomial.constantCoeff P * j) • jumpSloped L := by
  refine funext fun x => TrivSqZeroExt.ext ?_ (funext fun i => ?_)
  · change letterWeight L j E P x = letterWeight L 0 E P x +
      (MvPolynomial.constantCoeff P * j) * (jump L (height x) : ℂ)
    rw [letterWeight, letterWeight]
    ring
  · change letterSlope L j E P x i = letterSlope L 0 E P x i + (MvPolynomial.constantCoeff P * j) *
      (if i = toLex (.inr (Fin.last t)) then (jumpSlope L (height x) : ℂ) else 0)
    rw [letterSlope, letterSlope]
    split_ifs <;> ring

/-- The product of the functions of the letters `S v` at each vertex `v`. -/
def lettersAt (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) : SlopedFunction n (h+0) (t+1) :=
  ∏ v : Fin n, ((S v).map fun P => vertexFunction v (letterSloped L j E P)).prod

theorem lettersAt_vertices (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) :
    lettersAt (n := n) (t := t) L j E S = ∏ v : Fin n,
      vertexFunction v (withSlope (lettersWeight L j E (S v)) (lettersSlope L j E (S v))) := by
  have h1 (S : List (MvPolynomial (Fin (h+0)) ℂ)) : (S.map (letterSloped L j E)).prod =
      withSlope (lettersWeight L j E S) (lettersSlope (t := t) L j E S) := by
    induction S with
    | nil => rfl
    | cons P S ih =>
      rw [List.map_cons, List.prod_cons, ih]
      refine funext fun x => TrivSqZeroExt.ext rfl (funext fun i => ?_)
      rw [Pi.mul_apply, TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      change letterWeight L j E P x * lettersSlope L j E S x i +
          lettersWeight L j E S x * letterSlope L j E P x i =
        letterSlope L j E P x i * lettersWeight L j E S x +
          letterWeight L j E P x * lettersSlope L j E S x i
      ring
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← h1, map_list_prod, List.map_map]
  rfl

theorem lettersAt_fst (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) (x : Fin n → Space (h+0) (t+1)) :
    (lettersAt L j E S x).fst = ∏ v : Fin n, lettersWeight L j E (S v) (x v) := by
  rw [lettersAt_vertices]
  exact vertices_fst (fun v => withSlope (lettersWeight L j E (S v)) (lettersSlope L j E (S v))) x

/-- **The forms for the letters**: `lettersMap` and `lettersDifferential`. -/
theorem onForms_letters (S : ℕ → List (MvPolynomial (Fin (h+0)) ℂ)) (b : TestForm n (h+0) (t+1)) :
    onForms (lettersAt L j E S) (withDifferential b) =
      (lettersMap L j E S n b, lettersDifferential L j E S n b) := by
  rw [lettersAt_vertices]
  exact onForms_vertices (fun v => withSlope (lettersWeight L j E (S v))
    (lettersSlope L j E (S v))) b

theorem letterWeight_smooth (P : MvPolynomial (Fin (h+0)) ℂ) :
    letterWeight (t := t) L 0 E P = applyJet P E := funext fun x => by
  rw [letterWeight, mul_zero, zero_mul, add_zero]

/-- A letter without a jump is a smooth function. -/
theorem letter_smooth {E : Space (h+0) (t+1) → ℂ} (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hE' : HasCompactSupport E) (v : Fin n) (P : MvPolynomial (Fin (h+0)) ℂ) :
    IsSmooth (vertexFunction v (letterSloped L 0 E P)) := by
  have h1 : letterSlope (t := t) L 0 E P = spaceSlope (applyJet P E) := funext fun x =>
    funext fun i => by rw [letterSlope, mul_zero, zero_mul, ite_self, add_zero]
  rw [letterSloped, letterWeight_smooth, h1]
  exact .vertexFunction v (applyJet_bounded P hE hE')

end HTProof
end

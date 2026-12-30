module

public import HTProof.Uniform.DefectBlocks
public import HTProof.Uniform.SingletExpansion

/-!
# Multiples of the test fields of a theory with a defect

Layer F, for statements M3, M6 and M8 of `SPEC.md`, section 8. As in `SingletExpansion.lean` the components of the
test fields `φ` of the bulk and `ψ` of the defect are multiplied by numbers, one number for every letter. The test
field for the letters on the defect and the common extension of both test fields to the bulk are then multiplied by
the same numbers (`test_scale`, `ambientTest_scale`). So the value of a graph with vertices of both kinds is
multiplied by the product of the numbers of its remaining letters (`eval_polynomial_scale`). This holds for functions
of the graphs which are homogeneous in the test form (`HomogeneousValue`), in particular for the effective action and
for the anomaly.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct
open Graph.Defect.Intrinsic (Diagram Series)
open scoped Classical

/-! ## Functions of the graphs -/

section Homogeneous

variable {h t r s : ℕ}

/-- **The function `v` of the graphs with vertices of both kinds is homogeneous in the test form.** -/
def HomogeneousValue (v : Diagram h t r s → ℂ) : Prop := ∀ (d : Diagram h t r s) (c : ℂ) (hc : IsTestData (c • d.a)),
  v { d with a := c • d.a, test := hc } = c * v d

theorem density_smul {n m k : ℕ} (D : Finset (Fin n)) (Γ : Graph n (m + 1)) (E K : Finset (Fin (m + 1)))
    (u : Fin k → Fin (m + 1) × Fin (h+r)) (c : ℂ) (a : TestForm n (h+r) (t+s)) :
    Graph.Defect.Intrinsic.density D Γ E h t r s u (c • a) K =
      fun z => c * Graph.Defect.Intrinsic.density D Γ E h t r s u a K z := funext fun z => by
  rw [Graph.Defect.Intrinsic.density, Pi.smul_apply, map_smul, smul_mul_assoc, Graph.Defect.Intrinsic.density]
  refine (congrArg (_ * ·) (map_smul (Grassmann.coeff _) c _)).trans ?_
  rw [smul_eq_mul, mul_left_comm]

theorem integratePos_mul {E : Type} [NormedAddCommGroup E] [MeasureTheory.MeasureSpace E] {m : ℕ} (c : ℂ)
    (F : E × Graph.Defect.Times (m + 1) → ℂ) (u : Graph.Defect.Times (m + 1)) :
    Graph.Defect.integratePos (fun z => c * F z) u = c * Graph.Defect.integratePos F u :=
  MeasureTheory.integral_const_mul _ _

theorem value_mul {E : Type} [NormedAddCommGroup E] [MeasureTheory.MeasureSpace E] {m : ℕ} (c : ℂ)
    (F : E × Graph.Defect.Times (m + 1) → ℂ) (L : ℝ) :
    Graph.Defect.value (fun z => c * F z) L = c * Graph.Defect.value F L := by
  rw [Graph.Defect.value, Graph.Defect.value]
  simp only [integratePos_mul]
  exact MeasureTheory.integral_const_mul _ _

theorem face_mul {E : Type} [NormedAddCommGroup E] [MeasureTheory.MeasureSpace E] {m : ℕ} (a c : ℂ)
    (F : E × Graph.Defect.Times (m + 1) → ℂ) (e : Fin (m + 1)) (L : ℝ) :
    Graph.Defect.face a (fun z => c * F z) e L = fun t => c * Graph.Defect.face a F e L t := funext fun _ =>
  (congrArg (a * ·) (integratePos_mul c F _)).trans (mul_left_comm _ _ _)

/-- The value of a graph is homogeneous in the test form. -/
theorem effective_homogeneous (L : ℝ) : HomogeneousValue (h := h) (t := t) (r := r) (s := s)
    fun d => Graph.Defect.value d.density L := fun d c _ => by
  simp only [Diagram.density, density_smul, value_mul]

/-- The anomaly of a graph is homogeneous in the test form. -/
theorem anomaly_homogeneous (L : ℝ) :
    HomogeneousValue (h := h) (t := t) (r := r) (s := s) fun d => d.anomaly L := fun d c _ => by
  have h1 : Form.d (posFrame d.n (h+r) (t+s)) (c • d.a) = c • Form.d (posFrame d.n (h+r) (t+s)) d.a := by
    simpa using Form.d_linear (n := d.n) (H := h+r) (T := t+s) ({()} : Finset Unit) (fun _ => c) (fun _ => d.a)
      (fun _ => d.test)
  have h2 (e : Fin (d.m + 1)) : (∫ x in Graph.Defect.cube d.m L, ({ d with a := c • d.a, test := ‹_› } :
      Diagram h t r s).upperDensity L e x) = c * ∫ x in Graph.Defect.cube d.m L, d.upperDensity L e x := by
    simp only [Diagram.upperDensity, density_smul, face_mul]
    exact MeasureTheory.integral_const_mul _ _
  simp only [Diagram.anomaly]
  rw [Finset.sum_congr rfl fun e _ => h2 e]
  simp only [Diagram.kinetic, h1, density_smul, value_mul]
  rw [← Finset.mul_sum, mul_sub, mul_left_comm]
  rfl

end Homogeneous

/-! ## The test fields -/

section Fields

/-- The derivatives in the normal directions of a multiple of a smooth function. -/
theorem derive_mul {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
    {r : ℕ} (c : ℂ) {f : Normal.Ambient E r N → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Fin r)) :
    Normal.derive l (fun x => c * f x) = fun x => c * Normal.derive l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have h1 : Normal.frame.deriv a (fun x => c * f x) = fun x => c * Normal.frame.deriv a f x := by
      funext x
      have h2 := Frame.deriv_mul_const (F := Normal.frame) (j := a) ((hf.differentiable (by simp)) x) c
      simpa only [mul_comm] using h2
    change Normal.derive l (Normal.frame.deriv a _) = _
    rw [h1]
    exact ih (Normal.smooth hf [a])

variable {ν σ J : Type} [LinearOrder σ] {odd : ν → Bool} {H T : ℕ}

/-- Two test fields are equal if their components, differentials and parameters are equal. -/
theorem testField_ext {φ φ' : TestField odd H T σ J} (h1 : φ.fn = φ'.fn) (h2 : φ.forms = φ'.forms)
    (h3 : φ.params = φ'.params) : φ = φ' := by
  cases φ
  cases φ'
  cases h1
  cases h2
  cases h3
  rfl

variable {ι ι' : Type} {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) (z : ι → ℂ) (z' : ι' → ℂ)

/-- **The common extension of multiples of the test fields** to the bulk. -/
theorem ambientTest_scale :
    ambientTest G A (φ.scale z) (ψ.scale z') = (ambientTest G A φ ψ).scale (Sum.elim z z') := by
  refine testField_ext (funext ?_) rfl rfl
  rintro (i | i)
  · rfl
  · refine funext fun j => funext fun x => ?_
    change Normal.extend 0 (fun y => z' i * ψ.fn i j y) (Pairing.Defect.split h t r s x) =
      z' i * Normal.extend 0 (ψ.fn i j) (Pairing.Defect.split h t r s x)
    simp only [Normal.extend, Normal.term]
    ring

/-- **The test field for the letters on the defect** for multiples of the test fields. The components of the normal
derivatives of `φ_i` are multiplied by the number of `i`. -/
theorem test_scale : test G.odd A (φ.scale z) (ψ.scale z') =
    (test (r := r) G.odd A φ ψ).scale (Sum.elim (fun j => z j.1) z') := by
  refine testField_ext (funext ?_) rfl rfl
  rintro (i | i)
  · refine funext fun j => funext fun x => ?_
    change (if φ.forms i.1 j ∈ Set.range (Finset.map (Pairing.Defect.tangent h t r s)) then
      Normal.trace i.2 ((fun y => z i.1 * φ.fn i.1 j y) ∘ (Pairing.Defect.split h t r s).symm) else 0) x =
        z i.1 * (if φ.forms i.1 j ∈ Set.range (Finset.map (Pairing.Defect.tangent h t r s)) then
          Normal.trace i.2 (φ.fn i.1 j ∘ (Pairing.Defect.split h t r s).symm) else 0) x
    split_ifs
    · exact congrFun (derive_mul (z i.1) ((φ.smooth i.1 j).comp (Pairing.Defect.split h t r s).symm.contDiff)
        (Normal.indices i.2)) (x, 0)
    · exact (mul_zero _).symm
  · rfl

end Fields

/-! ## The value of a graph -/

section Polynomial

variable {ν σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {o : ν → Bool}
  {h t r s k n m : ℕ} (φ : TestField o (h+r) (t+s) σ J) (z : ν → ℂ) (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
  (hu : Dᶜ.Nonempty) (a : Fin k → ν) (w : Fin k → Fin (n + 1)) (b : R) (Γ : Graph (n + 1) m) (hg : Γ.Connected)
  (hk : 0 < k) (E : Finset (Fin m)) (hE : E ⊆ Γ.edgeSet D) (Q : EdgeJets m (Fin k) (h+r))

/-- **The factor of the remaining letters.** For a function of the graphs which is homogeneous in the test form the
value of a graph for the multiples `z i φ_i` is the product of the numbers of the remaining letters times the value
for `φ`. -/
theorem eval_polynomial_scale {v : Diagram h t r s → ℂ} (hv : HomogeneousValue v) :
    Series.eval v (polynomial (φ.scale z) D hD hu a w b Γ hg hk E hE Q) =
      (∏ i, z (a i)) • Series.eval v (polynomial φ D hD hu a w b Γ hg hk E hE Q) := by
  rw [polynomial, polynomial, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  cases m with
  | zero => exact (map_zero _).trans ((congrArg _ (map_zero _)).trans (smul_zero _)).symm
  | succ m =>
    refine (map_sum _ _ _).trans (Eq.trans ?_ (congrArg ((∏ i, z (a i)) • ·) (map_sum _ _ _)).symm)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let d : Diagram h t r s := ⟨n + 1, m, (shiftWord p).length, D, hD, hu, Γ, hg, E, hE, _,
      φ.remainder_test a j hk w (freeWord p), (shiftWord p).get⟩
    have h1 := remainderForm_scale φ z a hk j w (freeWord p)
    have h2 : IsTestData ((∏ i, z (a i)) • d.a) := h1 ▸ (φ.scale z).remainder_test a j hk w (freeWord p)
    have h3 : (⟨n + 1, m, (shiftWord p).length, D, hD, hu, Γ, hg, E, hE, _,
        (φ.scale z).remainder_test a j hk w (freeWord p), (shiftWord p).get⟩ : Diagram h t r s) =
          { d with a := (∏ i, z (a i)) • d.a, test := h2 } := by
      simp only [h1]
      rfl
    have h4 (d : Diagram h t r s) (y : Response σ R) : Series.eval v (Finsupp.single d y) = v d • y := by
      rw [Series.eval, Finsupp.lsum_single]
      rfl
    refine (h4 _ _).trans (Eq.trans ?_ (congrArg ((∏ i, z (a i)) • ·) (h4 d _)).symm)
    rw [h3, hv d, mul_smul]
    rfl

end Polynomial

end HTProof.Uniform
end

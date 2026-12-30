module

public import HTProof.Uniform.Action
public import HTProof.Uniform.DefectExpansion

/-!
# Block matrices for theories with a defect

Layer F, for statement M6 of `SPEC.md`, section 8. As in `HTProof.Uniform.BlockFields` the test fields `φ` of the
bulk and `ψ` of the defect are replaced by `φ ⊗ 1_n` and `ψ ⊗ 1_n`, with the component zero for all other entries of
the block matrices. The test field on the defect and the common extension of both test fields to the bulk are then
extended in the same way (`test_extends`, `ambientTest_extends`). So the part with `b` traces of the sum over all
graphs gets the factor `n^b` (`TraceFamily.defectSum_block`). This holds for functions of the graphs which are linear
in the test form, in particular for the effective action and for the anomaly.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Pairing.Defect.Intrinsic Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open Graph.Defect.Intrinsic (Diagram Series)
open Strings.Lines (Typed sizes)
open scoped Classical

/-! ## Graphs with the test form zero -/

section Zero

variable {h t r s : ℕ}

/-- The function `v` of the graphs with vertices of both kinds is zero for the test form zero. -/
def ZeroAtZero (v : Diagram h t r s → ℂ) : Prop := ∀ d : Diagram h t r s, d.a = 0 → v d = 0

theorem density_zero {n m k : ℕ} (D : Finset (Fin n)) (Γ : Graph n (m + 1)) (E K : Finset (Fin (m + 1)))
    (u : Fin k → Fin (m + 1) × Fin (h+r)) : Graph.Defect.Intrinsic.density D Γ E h t r s u 0 K = 0 :=
  funext fun z => by
    rw [Graph.Defect.Intrinsic.density, Pi.zero_apply, map_zero, zero_mul, map_zero, mul_zero]
    rfl

/-- The value of a graph is zero for the test form zero. -/
theorem effective_zeroAtZero (L : ℝ) : ZeroAtZero (h := h) (t := t) (r := r) (s := s)
    fun d => Graph.Defect.value d.density L := fun d hd => by
  have h1 : d.density = 0 := by rw [Diagram.density, hd, density_zero]
  simp only [h1, Graph.Defect.value, Graph.Defect.integratePos, Pi.zero_apply, MeasureTheory.integral_zero]

/-- The anomaly of a graph is zero for the test form zero. -/
theorem anomaly_zeroAtZero (L : ℝ) :
    ZeroAtZero (h := h) (t := t) (r := r) (s := s) fun d => d.anomaly L := fun d hd => by
  have h1 : Form.d (posFrame d.n (h+r) (t+s)) 0 = 0 := by
    simpa using Form.d_linear (n := d.n) (H := h+r) (T := t+s) (∅ : Finset Empty) (fun _ => 0) (fun i => i.elim)
      (fun i => i.elim)
  simp only [Diagram.anomaly, Diagram.upperDensity, Diagram.kinetic, hd, h1, density_zero, Graph.Defect.face,
    Graph.Defect.value, Graph.Defect.integratePos, Pi.zero_apply, MeasureTheory.integral_zero, mul_zero,
    Finset.sum_const_zero, sub_zero]

end Zero

/-! ## Extensions of test fields -/

section Extends

variable {ι ι' κ κ' σ J : Type} [LinearOrder σ] {h t r s : ℕ}

/-- The letters of both kinds. -/
def sumLetters (u : ι' → Option ι) (u' : κ' → Option κ) : ι' ⊕ κ' → Option (ι ⊕ κ) :=
  Sum.elim (fun x => (u x).map .inl) fun x => (u' x).map .inr

/-- The letters on the defect. -/
def defectLetters (u : ι' → Option ι) (u' : κ' → Option κ) : Label ι' κ' r → Option (Label ι κ r) :=
  Sum.elim (fun x => (u x.1).map fun y => .inl (y, x.2)) fun x => (u' x).map .inr

variable {G : PairingData ι (h+r) (t+s)} {G' : PairingData ι' (h+r) (t+s)} {A : PairingData κ h t}
  {A' : PairingData κ' h t} {u : ι' → Option ι} {u' : κ' → Option κ} {φ : TestField G.odd (h+r) (t+s) σ J}
  {φ' : TestField G'.odd (h+r) (t+s) σ J} {ψ : TestField A.odd h t σ J} {ψ' : TestField A'.odd h t σ J}
  (hφ : φ'.ExtendsByZero φ u) (hψ : ψ'.ExtendsByZero ψ u')
include hφ hψ

/-- The common extension of the test fields to the bulk. -/
theorem ambientTest_extends : (ambientTest G' A' φ' ψ').ExtendsByZero (ambientTest G A φ ψ) (sumLetters u u') where
  odd_eq := by
    rintro (x | x) y hy
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hφ.odd_eq x z hz
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hψ.odd_eq x z hz
  agree := by
    rintro (x | x) y hy
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hφ.agree x z hz
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨h1, h2, h3⟩ := hψ.agree x z hz
      refine ⟨funext fun j => ?_, funext fun j => ?_, h3⟩
      · change Normal.extend 0 (ψ'.fn x j) ∘ Pairing.Defect.split h t r s =
          Normal.extend 0 (ψ.fn z j) ∘ Pairing.Defect.split h t r s
        rw [h1]
      · change (ψ'.forms x j).map _ = (ψ.forms z j).map _
        rw [h2]
  zero := by
    rintro (x | x) hy
    · exact hφ.zero x (Option.map_eq_none_iff.mp hy)
    · have h1 := hψ.zero x (Option.map_eq_none_iff.mp hy)
      refine funext fun j => ?_
      change Normal.extend 0 (ψ'.fn x j) ∘ Pairing.Defect.split h t r s = 0
      rw [h1]
      funext y
      simp [Normal.extend, Normal.term]

/-- The test field for the letters on the defect. -/
theorem test_extends : (test G'.odd A' φ' ψ').ExtendsByZero (test G.odd A φ ψ) (defectLetters (r := r) u u') where
  odd_eq := by
    rintro (x | x) y hy
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hφ.odd_eq x.1 z hz
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hψ.odd_eq x z hz
  agree := by
    rintro (x | x) y hy
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨h1, h2, h3⟩ := hφ.agree x.1 z hz
      refine ⟨funext fun j => ?_, funext fun j => ?_, h3⟩
      · change (Pairing.Defect.restrict G'.odd h t r s φ').fn x j =
          (Pairing.Defect.restrict G.odd h t r s φ).fn (z, x.2) j
        simp only [Pairing.Defect.restrict, h1, h2]
      · change Pairing.Defect.pull h t r s (φ'.forms x.1 j) = Pairing.Defect.pull h t r s (φ.forms z j)
        rw [h2]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hψ.agree x z hz
  zero := by
    rintro (x | x) hy
    · have h1 := hφ.zero x.1 (Option.map_eq_none_iff.mp hy)
      refine funext fun j => ?_
      change (Pairing.Defect.restrict G'.odd h t r s φ').fn x j = 0
      simp only [Pairing.Defect.restrict, h1]
      split_ifs
      · exact Normal.trace_zero _
      · rfl
    · exact hψ.zero x (Option.map_eq_none_iff.mp hy)

end Extends

/-! ## The terms of the graphs -/

section Polynomial

variable {ν ν' σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R] {o : ν → Bool}
  {o' : ν' → Bool} {h t r s k n m : ℕ} {φ : TestField o (h+r) (t+s) σ J} {φ' : TestField o' (h+r) (t+s) σ J}
  {u : ν' → Option ν} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (w : Fin k → Fin (n + 1)) (b : R)
  (Γ : Graph (n + 1) m) (hg : Γ.Connected) (hk : 0 < k) (E : Finset (Fin m)) (hE : E ⊆ Γ.edgeSet D)
  (Q : EdgeJets m (Fin k) (h+r))

theorem polynomial_along (φ : TestField o (h+r) (t+s) σ J) (a : Fin k → ν) (c : Fin k → Bool)
  (hc : ∀ i, c i = o (a i)) :
    polynomial (along φ a c hc) D hD hu id w b Γ hg hk E hE Q = polynomial φ D hD hu a w b Γ hg hk E hE Q := rfl

/-- On letters which belong to letters of `φ` the terms of the graphs are those of `φ`. -/
theorem polynomial_extends (hφ : φ'.ExtendsByZero φ u) {a : Fin k → ν} {a' : Fin k → ν'}
    (h : ∀ i, u (a' i) = some (a i)) :
    polynomial φ' D hD hu a' w b Γ hg hk E hE Q = polynomial φ D hD hu a w b Γ hg hk E hE Q := by
  rw [← polynomial_along D hD hu w b Γ hg hk E hE Q φ a (o ∘ a) (fun _ => rfl),
    ← polynomial_along D hD hu w b Γ hg hk E hE Q φ' a' (o ∘ a) (fun i => (hφ.odd_eq _ _ (h i)).symm),
    along_extends hφ h]

/-- If the components of one of the letters are zero, the value of the graph is zero. -/
theorem eval_polynomial_zero {v : Diagram h t r s → ℂ} (hv : ZeroAtZero v) {a : Fin k → ν} {i : Fin k}
    (hi : φ.fn (a i) = 0) : Series.eval v (polynomial φ D hD hu a w b Γ hg hk E hE Q) = 0 := by
  rw [polynomial, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul]
  refine smul_eq_zero_of_right _ ?_
  cases m with
  | zero => exact map_zero _
  | succ m =>
    refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
    have h1 := hv ⟨n + 1, m, (shiftWord p).length, D, hD, hu, Γ, hg, E, hE, _,
      φ.remainder_test a j hk w (freeWord p), (shiftWord p).get⟩ (remainderForm_zero φ hi j w (freeWord p))
    rw [Series.eval, Finsupp.lsum_single, h1, zero_smul]
    rfl

end Polynomial

section Blocks

variable {ι κ C I K σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s l n : ℕ} {q : Types ι C}
  {q' : Types κ C}
  {τ : I → C} [Fintype I] {χ₀ : K → C} [Fintype K] {R : Type} [Ring R] [Algebra ℂ R] {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t}

omit [Fintype I] [Fintype K] in
/-- A diagonal block of an entry of both kinds. -/
theorem sumLetters_entry (x : Entry (q.sum q') (blockTypes τ χ₀ n)) :
    sumLetters unblock unblock (splitEntry x) = (unblock x).map splitEntry := by
  obtain ⟨⟨i | i, p | p, p' | p'⟩, hx⟩ := x
  · change Option.map _ (if p.2 = p'.2 then _ else _) = Option.map _ (if p.2 = p'.2 then _ else _)
    split_ifs <;> rfl
  any_goals rfl
  · change Option.map _ (if p.2 = p'.2 then _ else _) = Option.map _ (if p.2 = p'.2 then _ else _)
    split_ifs <;> rfl

omit [Fintype I] [Fintype K] in
/-- A diagonal block of an entry on the defect. -/
theorem defectLetters_entry (x : Entry (defectTypes q q' r) (blockTypes τ χ₀ n)) :
    defectLetters unblock unblock (labelEntry x) = (unblock x).map labelEntry := by
  obtain ⟨⟨⟨i, b⟩ | i, p | p, p' | p'⟩, hx⟩ := x
  · change Option.map _ (if p.2 = p'.2 then _ else _) = Option.map _ (if p.2 = p'.2 then _ else _)
    split_ifs <;> rfl
  any_goals rfl
  · change Option.map _ (if p.2 = p'.2 then _ else _) = Option.map _ (if p.2 = p'.2 then _ else _)
    split_ifs <;> rfl

variable {F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J}
  {F' : TestField (Sum.elim (G.matrices q (blockTypes τ χ₀ n)).odd (A.matrices q' (blockTypes τ χ₀ n)).odd)
    (h+r) (t+s) σ J}
  (hF : F'.ExtendsByZero F (sumLetters unblock unblock)) {v : Diagram h t r s → ℂ} (hv : ZeroAtZero v)
include hF hv

/-- **The factor `n^b` for `b` traces**, for one graph with vertices of both kinds. -/
theorem defectSurfaceTerm_block (D : Finset (Fin (l + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (l + 1) → TraceWord (q.sum q') (h+r)) (a : Fin (l + 1) → ℕ) (c : Fin (l + 1) → Coeff C R)
    (p : Matching (owner (lists x))) : Series.eval v (defectSurfaceTerm G A F' D hD hu χ x a c p) =
      (n : ℂ) ^ cycleCount (newWords p (nextAll x)) • Series.eval v (defectSurfaceTerm G A F D hD hu χ x a c p) := by
  unfold defectSurfaceTerm
  split_ifs with hp
  swap
  · rw [map_zero, smul_zero]
  dsimp only
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (traceSum_map _ _ (Series.eval v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (Series.eval v).toAddMonoidHom _).symm))
  refine traceSum_block _ _ _ _ (fun y' y h1 => ?_) fun y' i h1 => ?_
  · have h2 (j) : sumLetters unblock unblock ((splitEntry ∘ y') j) = some ((splitEntry ∘ y) j) := by
      rw [Function.comp_apply, sumLetters_entry, h1]
      rfl
    exact congrArg (Series.eval v) (polynomial_extends D hD hu _ _ _ _ _ _ _ _ hF h2)
  · have h2 : sumLetters unblock unblock ((splitEntry ∘ y') i) = none := by
      rw [Function.comp_apply, sumLetters_entry, h1]
      rfl
    exact eval_polynomial_zero D hD hu _ _ _ _ _ _ _ _ hv (hF.zero _ h2)

/-- The factor `n^b` for the sum over the graphs with vertices of both kinds. -/
theorem TraceFamily.mixedExpansion_block (f : TraceFamily q (h+r) (Coeff C R))
    (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) (χ : Orientation) (N : ℕ) :
    evaluateSum (Series.eval v) (f.mixedExpansion G A f' F' χ N) =
      scaleWords n (evaluateSum (Series.eval v) (f.mixedExpansion G A f' F χ N)) := by
  unfold TraceFamily.mixedExpansion
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  split_ifs with hD
  · simp only [map_sum, evaluateSum_single, scaleWords_single]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [defectSurfaceTerm_block hF hv, ← Finsupp.smul_single]
  · simp only [map_zero]

omit hF hv
variable (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The factor `n^b` for `b` traces**, for the whole sum over the graphs of a theory with a defect. -/
theorem TraceFamily.defectSum_block (f : TraceFamily q (h+r) (Coeff C R))
    (f' : TraceFamily (defectTypes q q' r) h (Coeff C R)) {w : ∀ {H T : ℕ}, TestIntegral H T → ℂ}
    (hw : TestIntegral.IsLinear (H := h+r) (T := t+s) w) (hw' : TestIntegral.IsLinear (H := h) (T := t) w)
    (hv : ZeroAtZero v) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    f.defectSum (blockField χ₀ n φ) (blockField χ₀ n ψ) f' w v s' χ N =
      scaleWords n (f.defectSum φ ψ f' w v s' χ N) := by
  have h1 : (blockField χ₀ n φ).ExtendsByZero φ unblock := pull_extends φ unblock _
  have h2 : (blockField χ₀ n ψ).ExtendsByZero ψ unblock := pull_extends ψ unblock _
  have h3 := f'.expansion_block (G := theory G.odd A r) (Names.defect G A) (Names.defect G A) (test_extends h1 h2)
    defectLetters_entry hw' (s' (h+t)) N
  rw [TraceFamily.defectSum, TraceFamily.defectSum, map_add, map_add, expansion_blockField χ₀ n φ hw, h3,
    TraceFamily.mixedExpansion_block (ambientTest_extends h1 h2) hv]

end Blocks

end HTProof.Uniform
end

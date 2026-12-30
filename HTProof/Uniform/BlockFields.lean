module

public import HTProof.Fields.AwayTests
public import HTProof.Uniform.Expansion
public import HTProof.Universal.Wall.LinearValues

/-!
# Test fields with values in block matrices

Layer F, for statements M3 and M6 of `SPEC.md`, section 8. A test field for the entries of the matrices is extended
to the block matrices of `HTProof.Uniform.Blocks`: it is `φ ⊗ 1_n` for the indices in `n` equal blocks, and zero for
all other entries (`TestField.pull`, `TestField.ExtendsByZero`). Then the value of the sum over the graphs with `b` new
words gets the factor `n^b` (`TraceFamily.expansion_block`). This holds for every function of the graphs which is
linear in the test form, in particular for the effective action and for the anomaly.
-/

@[expose] public section
noncomputable section

namespace HTProof.Uniform

open Equiv (Perm)
open Strings Pairing Pairing.Operator Pairing.Koszul Graph TensorProduct
open Pairing.Operator.JetWord (owner labels jets degree)
open scoped Classical

section Pull

variable {ν ν' σ J R : Type} [LinearOrder σ] [Ring R] [Algebra ℂ R] {o : ν → Bool} {o' : ν' → Bool} {H T k n m : ℕ}

/-- **A test field for other letters.** The letter `x` has the component of the letter `u x`, and the component zero
if `u x` is not a letter. -/
def _root_.HTProof.Pairing.TestField.pull (φ : TestField o H T σ J) (u : ν' → Option ν)
    (hu : ∀ x y, u x = some y → o' x = o y) : TestField o' H T σ J where
  fn x j := (u x).elim 0 fun y => φ.fn y j
  smooth x j := by
    cases u x with
    | none => exact contDiff_const
    | some y => exact φ.smooth y j
  compact x j := by
    cases u x with
    | none => exact HasCompactSupport.zero
    | some y => exact φ.compact y j
  forms x j := (u x).elim ∅ fun y => φ.forms y j
  params x j := (u x).elim ∅ fun y => φ.params y j
  parity x j h := by
    cases hx : u x with
    | none => exact absurd (by rw [hx]; rfl) h
    | some y =>
      rw [hx] at h
      rw [hu x y hx]
      exact φ.parity y j h

/-- **The test field `φ'` extends `φ` by zero.** The letter `x` has the components of the letter `u x`, and all
components zero if `u x` is not a letter. -/
structure _root_.HTProof.Pairing.TestField.ExtendsByZero (φ' : TestField o' H T σ J) (φ : TestField o H T σ J)
    (u : ν' → Option ν) : Prop where
  /-- The letters `x` and `u x` have the same parity. -/
  odd_eq : ∀ x y, u x = some y → o' x = o y
  /-- They have the same components. -/
  agree : ∀ x y, u x = some y → φ'.fn x = φ.fn y ∧ φ'.forms x = φ.forms y ∧ φ'.params x = φ.params y
  /-- The components of the other letters are zero. -/
  zero : ∀ x, u x = none → φ'.fn x = 0

theorem pull_extends (φ : TestField o H T σ J) (u : ν' → Option ν) (hu : ∀ x y, u x = some y → o' x = o y) :
    (φ.pull u hu).ExtendsByZero φ u where
  odd_eq := hu
  agree x y h := by
    refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
    · change (u x).elim 0 _ = _
      rw [h]
      rfl
    · change (u x).elim ∅ _ = _
      rw [h]
      rfl
    · change (u x).elim ∅ _ = _
      rw [h]
      rfl
  zero x h := funext fun j => by
    change (u x).elim 0 _ = _
    rw [h]
    rfl

/-- The components at given letters as a test field for these letters. -/
def along (φ : TestField o H T σ J) (a : Fin k → ν) (c : Fin k → Bool) (hc : ∀ i, c i = o (a i)) :
    TestField c H T σ J :=
  ⟨fun i => φ.fn (a i), fun i => φ.smooth (a i), fun i => φ.compact (a i), fun i => φ.forms (a i),
    fun i => φ.params (a i), fun i j h => (φ.parity (a i) j h).trans (by rw [hc])⟩

variable {φ : TestField o H T σ J} {φ' : TestField o' H T σ J} {u : ν' → Option ν}

theorem along_extends (hφ : φ'.ExtendsByZero φ u) {a : Fin k → ν} {a' : Fin k → ν'} (h : ∀ i, u (a' i) = some (a i)) :
    along φ' a' (o ∘ a) (fun i => (hφ.odd_eq _ _ (h i)).symm) = along φ a (o ∘ a) fun _ => rfl := by
  have h1 {f f' : Fin k → J → Space H T → ℂ} {g g' : Fin k → J → Finset (Directions H T)}
      {p p' : Fin k → J → Finset σ} (hf : f = f') (hg : g = g') (hp : p = p') (h1 h2 h3 h1' h2' h3') :
      (⟨f, h1, h2, g, p, h3⟩ : TestField (o ∘ a) H T σ J) = ⟨f', h1', h2', g', p', h3'⟩ := by
    subst hf hg hp
    rfl
  exact h1 (funext fun i => (hφ.agree _ _ (h i)).1) (funext fun i => (hφ.agree _ _ (h i)).2.1)
    (funext fun i => (hφ.agree _ _ (h i)).2.2) _ _ _ _ _ _

variable [Fintype σ] [Fintype J]

theorem edgePolynomial_along (φ : TestField o H T σ J) (a : Fin k → ν) (c : Fin k → Bool) (hc : ∀ i, c i = o (a i))
    (ρ : Fin k → Fin (n + 1)) (Γ : Graph (n + 1) m) (r : R) (hk : 0 < k) (hg : Γ.Connected) :
    (along φ a c hc).edgePolynomial id ρ Γ r hk hg = φ.edgePolynomial a ρ Γ r hk hg := rfl

theorem vertexTerm_along (φ : TestField o H T σ J) (a : Fin k → ν) (c : Fin k → Bool) (hc : ∀ i, c i = o (a i))
    (hk : 0 < k) (z : Fin k → MvPolynomial (Fin H) ℂ) (r : R) :
    (along φ a c hc).vertexTerm r ⟨k, hk, id, z⟩ = φ.vertexTerm r ⟨k, hk, a, z⟩ := rfl

/-- On letters which belong to letters of `φ` the terms of the graphs are those of `φ`. -/
theorem edgePolynomial_extends (hφ : φ'.ExtendsByZero φ u) {a : Fin k → ν} {a' : Fin k → ν'}
    (h : ∀ i, u (a' i) = some (a i)) (ρ : Fin k → Fin (n + 1)) (Γ : Graph (n + 1) m) (r : R) (hk : 0 < k)
    (hg : Γ.Connected) : φ'.edgePolynomial a' ρ Γ r hk hg = φ.edgePolynomial a ρ Γ r hk hg := by
  rw [← edgePolynomial_along φ a (o ∘ a) (fun _ => rfl),
    ← edgePolynomial_along φ' a' (o ∘ a) (fun i => (hφ.odd_eq _ _ (h i)).symm), along_extends hφ h]

theorem vertexTerm_extends (hφ : φ'.ExtendsByZero φ u) (hk : 0 < k) {a : Fin k → ν} {a' : Fin k → ν'}
    (h : ∀ i, u (a' i) = some (a i)) (z : Fin k → MvPolynomial (Fin H) ℂ) (r : R) :
    φ'.vertexTerm r ⟨k, hk, a', z⟩ = φ.vertexTerm r ⟨k, hk, a, z⟩ := by
  rw [← vertexTerm_along φ a (o ∘ a) (fun _ => rfl),
    ← vertexTerm_along φ' a' (o ∘ a) (fun i => (hφ.odd_eq _ _ (h i)).symm), along_extends hφ h]

omit [Fintype σ] [Fintype J] in
/-- If the components of one of the letters are zero, the test form is zero. -/
theorem remainderForm_zero (φ : TestField o H T σ J) {a : Fin k → ν} {i : Fin k} (h : φ.fn (a i) = 0) (j : Fin k → J)
    (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) : φ.remainderForm a j ρ l = 0 :=
  funext fun x => partialJet_separated_zero _ _ _ _ _ i (by
    rw [h]
    simp)

variable {f : TestIntegral H T → ℂ} (hf : TestIntegral.IsLinear f)
include hf

theorem value_edgePolynomial_zero (φ : TestField o H T σ J) {a : Fin k → ν} {i : Fin k} (h : φ.fn (a i) = 0)
    (ρ : Fin k → Fin (n + 1)) (Γ : Graph (n + 1) m) (r : R) (hk : 0 < k) (hg : Γ.Connected) (U : EdgeJets m (Fin k) H) :
    IntegralSum.value f (φ.edgePolynomial a ρ Γ r hk hg U) = 0 := by
  induction U using MvPolynomial.induction_on' with
  | add U V hU hV => rw [map_add, map_add, hU, hV, add_zero]
  | monomial d z =>
    rw [TestField.edgePolynomial_monomial, map_smul]
    refine smul_eq_zero_of_right _ ?_
    cases m with
    | zero => exact map_zero _
    | succ m =>
      refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
      rw [IntegralSum.value_single]
      refine smul_eq_zero_of_left ?_ _
      have h1 {b : TestForm (n + 1) H T} (hb : IsTestData b) (h0 : b = 0) {l : ℕ} (q : Fin l → Fin (m + 1) × Fin H) :
          f (.edges Γ hg b hb q) = 0 := by
        subst h0
        simpa using hf.edges Γ hg q (∅ : Finset Empty) (fun _ => 0) (fun i => i.elim) (fun i => i.elim)
          (by simpa using hb)
      exact h1 _ (remainderForm_zero φ h j ρ _) _

theorem value_vertexTerm_zero (φ : TestField o H T σ J) (x : JetWord ν H) {i : Fin x.len} (h : φ.fn (x.label i) = 0)
    (r : R) : IntegralSum.value f (φ.vertexTerm r x) = 0 := by
  refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun d _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ?_))
  refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_)
  rw [IntegralSum.value_single]
  refine smul_eq_zero_of_left ?_ _
  have h1 {b : TestForm 1 H T} (hb : IsTestData b) (h0 : b = 0) : f (.vertex b hb) = 0 := by
    subst h0
    simpa using hf.vertex (∅ : Finset Empty) (fun _ => 0) (fun i => i.elim) (fun i => i.elim) (by simpa using hb)
  exact h1 _ (remainderForm_zero φ h j _ _)

end Pull

/-! ## The sums over the graphs -/

section Blocks

variable {ι ν ν' A I K σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {q : Types ι A} {H T n l : ℕ} {R : Type}
  [Ring R] [Algebra ℂ R] {G : PairingData ι H T} {τ : I → A} [Fintype I] {κ : K → A} [Fintype K] {o : ν → Bool}
  {o' : ν' → Bool} (e : Names q τ G.odd o) (e' : Names q (blockTypes τ κ n) G.odd o') {φ : TestField o H T σ J}
  {φ' : TestField o' H T σ J} {u : ν' → Option ν} (hφ : φ'.ExtendsByZero φ u)
  (hn : ∀ x, u (e'.name x) = (unblock x).map e.name) {f : TestIntegral H T → ℂ} (hf : TestIntegral.IsLinear f)
include hφ hn hf

/-- **The factor `n^b` for `b` traces**, for one graph. -/
theorem surfaceTerm_block (x : Fin (l + 1) → TraceWord q H) (t : Fin (l + 1) → ℕ) (c : Fin (l + 1) → Coeff A R)
    (p : Matching (owner (lists x))) : IntegralSum.value f (surfaceTerm G e' φ' x t c p) =
      (n : ℂ) ^ cycleCount (newWords p (nextAll x)) • IntegralSum.value f (surfaceTerm G e φ x t c p) := by
  unfold surfaceTerm
  split_ifs with hp
  swap
  · rw [map_zero, smul_zero]
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (traceSum_map _ _ (IntegralSum.value f).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (IntegralSum.value f).toAddMonoidHom _).symm))
  refine traceSum_block _ _ _ _ (fun y' y h => ?_) fun y' s h => ?_
  · have h1 (s) : u ((e'.name ∘ y') s) = some ((e.name ∘ y) s) := by
      rw [Function.comp_apply, hn, h]
      rfl
    have h2 := edgePolynomial_extends hφ h1 (freeOwner p) (graph p)
      (tupleSurface x p R * collect (degree G.odd ∘ lists x) t c Finset.univ) hp.2 hp.1
    exact congrArg (IntegralSum.value f) (LinearMap.congr_fun h2 _)
  · have h1 : u ((e'.name ∘ y') s) = none := by
      rw [Function.comp_apply, hn, h]
      rfl
    exact value_edgePolynomial_zero hf φ' (hφ.zero _ h1) _ _ _ _ _ _

theorem vertexSum_block (X : TraceWord q H) (c : Coeff A R) :
    IntegralSum.value f (vertexSum e' φ' X c) = (n : ℂ) ^ X.words • IntegralSum.value f (vertexSum e φ X c) := by
  refine (traceSum_map _ _ (IntegralSum.value f).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (IntegralSum.value f).toAddMonoidHom _).symm))
  refine traceSum_block _ _ _ _ (fun y' y h => ?_) fun y' s h => ?_
  · have h1 (s) : u ((e'.name ∘ y') s) = some ((e.name ∘ y) s) := by
      rw [Function.comp_apply, hn, h]
      rfl
    exact congrArg (IntegralSum.value f) (vertexTerm_extends hφ X.pos h1 X.jet c)
  · have h1 : u ((e'.name ∘ y') s) = none := by
      rw [Function.comp_apply, hn, h]
      rfl
    exact value_vertexTerm_zero hf φ' ⟨X.len, X.pos, e'.name ∘ y', X.jet⟩ (i := s) (hφ.zero _ h1) c

/-- **The factor `n^b` for `b` traces.** On the test field `φ ⊗ 1_n`, with the component zero for all other entries,
the part of the sum over the graphs with `b` new words is `n^b` times that for `φ`. -/
theorem TraceFamily.expansion_block (g : TraceFamily q H (Coeff A R)) (s : ℕ → ℂ) (N : ℕ) :
    evaluateSum (IntegralSum.value f) (g.expansion e' φ' s N) =
      scaleWords n (evaluateSum (IntegralSum.value f) (g.expansion e φ s N)) := by
  unfold TraceFamily.expansion
  simp only [map_add, map_smul, map_sum, evaluateSum_single, scaleWords_single, surfaceTerm_block e e' hφ hn hf,
    vertexSum_block e e' hφ hn hf]
  have h (b : ℕ) (z : ℂ) (x : Response σ (Coeff A R)) : Finsupp.single b (z • (n : ℂ) ^ b • x) =
      (n : ℂ) ^ b • Finsupp.single b (z • x) := by rw [smul_comm, Finsupp.smul_single]
  simp only [h, ← Finsupp.smul_single]

end Blocks

end HTProof.Uniform
end

module

public import HTProof.Fields.Wall.PureGraphs
public import HTProof.Fields.Wall.StepCouplings
public import HTProof.Fields.Wall.WallSums

/-!
# Words with only letters `e` do not matter

Layer D, for statement D13 of `SPEC.md`. In the theory with the additional letters `e` and `f` let
the couplings contain `f` only in the source on the wall (`StepCoupling`). Consider two test fields
with the same components for `e` and `f`. Then the difference of the two actions, or of the two
anomalies, can be computed without the words with only letters `e` in the couplings
(`StepCoupling.difference_core`). For a graph with such a word at a vertex has the same value for
the two test fields (`PureGraphs.lean`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul Operator TensorProduct JetWord
open scoped Classical

section Zero

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {H T n : ℕ}

/-! ### Words with the coefficient zero -/

/-- The words of two families, with the coefficient zero for the words of the second one. -/
def Family.addZero {H : ℕ} (b u : Family ι H R) : Family ι H R :=
  ⟨b.Index ⊕ u.Index, inferInstance, Sum.elim b.word u.word, Sum.elim b.parity u.parity,
    Sum.elim b.coeff 0⟩

theorem Family.Homogeneous.addZero {F : PairingData ι H T} {P : Parameters R} {d : ℕ}
    {b u : Family ι H R} (hb : b.Homogeneous F P d) (hu : u.Homogeneous F P d) :
    (b.addZero u).Homogeneous F P d :=
  Sum.forall.mpr ⟨hb, fun k => ⟨(hu k).1, (map_zero _).trans (smul_zero _).symm⟩⟩

theorem Family.value_addZero (F : PairingData ι H T) (b u : Family ι H R) :
    (b.addZero u).value F = b.value F :=
  (Fintype.sum_sum_type _).trans ((congrArg (b.value F + ·)
    (Finset.sum_eq_zero fun k _ => tmul_zero _ (F.wordClass (u.word k)))).trans (add_zero _))

omit [Ring R] [Algebra ℂ R] in
/-- A difference of two functions of the coefficients of a tuple of words does not depend on the
coefficients `c k` for which the two functions agree. -/
theorem sub_coeff {M K : Type} [AddCommGroup M] {T T' : (Fin n → R) → M} {c c' : K → R}
    {k : Fin n → K} (h : ∀ v, c (k v) ≠ c' (k v) → ∀ r, T r = T' r) :
    T (c ∘ k) - T' (c ∘ k) = T (c' ∘ k) - T' (c' ∘ k) := by
  by_cases h1 : c ∘ k = c' ∘ k
  · rw [h1]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp h1
    rw [h v hv, h v hv, sub_self, sub_self]

open Defect.Intrinsic.Wall in
/-- Let the words of `u` have only letters `e`. The difference of the sums over the graphs of a
theory for two test fields with the same components for `e` and `f` does not depend on their
coefficients. -/
theorem graphSum_sub_pure (F : PairingData ι H T) {φ φ' : TestField F.odd H T σ J} {e f : ι}
    (hF : ∀ a b, F.pair a b ≠ 0 → (a = e → b = f) ∧ (b = e → a = f)) (he : φ.SameOn φ' e)
    (hf : φ.SameOn φ' f) (ℏ : R) (w : ℕ → ℂ) {b u : Family ι H R}
    (hb : ∀ k, (∀ j, ((b.add u).word k).label j ≠ f) ∨ ((b.add u).word k).len = 1)
    (hu : ∀ k j, (u.word k).label j = e) (I : TestIntegral H T → ℂ) (N : ℕ) :
    graphSum F φ ℏ (b.add u) (fun _ _ => I) w N - graphSum F φ' ℏ (b.add u) (fun _ _ => I) w N =
      graphSum F φ ℏ (b.addZero u) (fun _ _ => I) w N -
        graphSum F φ' ℏ (b.addZero u) (fun _ _ => I) w N := by
  simp only [graphSum_eq, ← Finset.sum_sub_distrib, ← smul_sub, tupleSum_eq]
  refine Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  refine sub_coeff (T := fun r => IntegralSum.value I (wordTuple F φ ℏ w ((b.add u).word ∘ k)
    ((b.add u).parity ∘ k) r)) (T' := fun r => IntegralSum.value I (wordTuple F φ' ℏ w
      ((b.add u).word ∘ k) ((b.add u).parity ∘ k) r)) (c := (b.add u).coeff)
        (c' := (b.addZero u).coeff) fun v hv r => congrArg _ ?_
  refine wordTuple_same F hF he hf ℏ w (fun v => hb (k v)) (v₀ := v) ?_ _ _
  rcases h1 : k v with i | i
  exacts [(hv (h1 ▸ rfl)).elim, hu i]

end Zero

/-! ### The difference of the sums over graphs -/

namespace Defect.Intrinsic.Wall

open PairingData (withStep_compatible)

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t : ℕ} {P : Parameters R} {G : PairingData ι (h+0) (t+1)} {A : PairingData κ h t}
  {φ φ' : TestField G.withStep.odd (h+0) (t+1) σ J} (hφ : ∀ x : Bool, φ.SameOn φ' (.inr x))
  (ψ ψ' : TestField A.odd h t σ J) (q : Quantity)

include hφ

omit [Fintype σ] [Fintype J] in
theorem test_same (x : Bool) (n : Fin 0 → ℕ) :
    (test G.withStep.odd A φ ψ).SameOn (test G.withStep.odd A φ' ψ') (.inl (.inr x, n)) := by
  obtain ⟨h1, h2, h3⟩ := hφ x
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · change (if φ.forms (.inr x) j ∈ _ then Normal.trace n (φ.fn (.inr x) j ∘ _) else 0) =
      if φ'.forms (.inr x) j ∈ _ then Normal.trace n (φ'.fn (.inr x) j ∘ _) else 0
    rw [h1, h2]
  · change pull h t 0 1 (φ.forms (.inr x) j) = pull h t 0 1 (φ'.forms (.inr x) j)
    rw [h2]
  · exact congrFun h3 j

/-- Let the words of `u` and `u'` have only letters `e`. The difference of the sums over graphs for
two test fields with the same components for `e` and `f` does not depend on their coefficients. -/
theorem family_sub_pure (ℏ : R) {b u : Family (ι ⊕ Bool) (h+0) R}
    {y u' : Family (Label (ι ⊕ Bool) κ 0) h R}
    (hb : ∀ k, (b.add u).word k ∈ StepLabels.partnerFree id (h+0))
    (hy : ∀ k, (y.add u').word k ∈ StepLabels.partnerFree wallKind h ∨
      IsSource ((y.add u').word k)) (hu : ∀ k l, (u.word k).label l = .inr false)
    (hu' : ∀ k l, (u'.word k).label l = .inl (.inr false, 0)) (N : ℕ) (L : ℝ) :
    q.family (G := G.withStep) φ ψ ℏ (b.add u) (y.add u') N L -
        q.family (G := G.withStep) φ' ψ' ℏ (b.add u) (y.add u') N L =
      q.family (G := G.withStep) φ ψ ℏ (b.addZero u) (y.addZero u') N L -
        q.family (G := G.withStep) φ' ψ' ℏ (b.addZero u) (y.addZero u') N L := by
  simp only [Quantity.family_eq, add_sub_add_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine graphSum_sub_pure G.withStep (e := .inr false) (f := .inr true) ?_ (hφ false)
      (hφ true) ℏ _ (fun k => .inl (hb k)) hu _ N
    rintro (i | _ | _) (j | _ | _) <;> simp [PairingData.withStep]
  · refine graphSum_sub_pure (theory G.withStep.odd A 0) (e := .inl (.inr false, 0))
      (f := .inl (.inr true, 0)) ?_ (test_same hφ ψ ψ' false 0) (test_same hφ ψ ψ' true 0) ℏ _
        (fun k => (hy k).imp (fun h j hj => h j (congrArg wallKind hj)) And.left) hu' _ N
    rintro (i | i) (j | j) hn
    exacts [(hn rfl).elim, (hn rfl).elim, (hn rfl).elim, ⟨fun h => (Sum.inr_ne_inl h).elim,
      fun h => (Sum.inr_ne_inl h).elim⟩]
  · simp only [mixedSum_eq, ← Finset.sum_sub_distrib, ← smul_sub, mixedTuple_marked]
    refine Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    let x := Sum.elim (bulkWord κ ∘ (b.add u).word) (defectWord ∘ (y.add u').word) ∘ k
    let T (F : TestField (Sum.elim G.withStep.odd A.odd) (h+0) (t+1) σ J) (r : Fin (n+1) → R) :=
      markedTuple (marked k) G.withStep A F (q.orientation h t 0 1) ℏ x
        (Sum.elim (b.add u).parity (y.add u').parity ∘ k) r
    refine sub_coeff (T := fun r => Graph.Defect.Intrinsic.Series.eval (q.diagram .id .d L)
        (T (ambientTest G.withStep A φ ψ) r))
      (T' := fun r => Graph.Defect.Intrinsic.Series.eval (q.diagram .id .d L)
        (T (ambientTest G.withStep A φ' ψ') r))
      (c := Sum.elim (b.add u).coeff (y.add u').coeff)
      (c' := Sum.elim (b.addZero u).coeff (y.addZero u').coeff) fun v hv r => congrArg _ ?_
    have h1 (i : Bool) : (ambientTest G.withStep A φ ψ).SameOn (ambientTest G.withStep A φ' ψ')
        (.inl (.inr i)) := hφ i
    refine markedTuple_same (marked k) G A h1 _ ℏ (fun v => tuple_partnerFree hb hy (k v))
      (v₀ := v) ?_ _ r
    rcases h1 : k v with (i | i) | (i | i)
    · exact (hv (h1 ▸ rfl)).elim
    · exact fun j => congrArg _ (hu i j)
    · exact (hv (h1 ▸ rfl)).elim
    · exact fun j => congrArg (fun a => (asJet a).1) (hu' i j)

/-- **Words with only letters `e` do not matter.** For two test fields with the same components for
`e` and `f` the difference of the actions, or of the anomalies, can be computed without the words
with only letters `e` in the couplings. -/
theorem StepCoupling.difference_core (hG : G.fields.Compatible) (hA : A.fields.Compatible)
    (hd : 0 < h+t) (X : StepCoupling G A P) (j : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ}
    (hN : Finite.vertexBound P (bulkLift X.bulkWords) ≤ N) :
    q.coupling (G := G.withStep) φ ψ X.bulk (X.wall j) L -
        q.coupling (G := G.withStep) φ' ψ' X.bulk (X.wall j) L =
      q.family (G := G.withStep) φ ψ P.hbar (bulkLift X.bulkWords) (X.wallCoreFamily j) N L -
        q.family (G := G.withStep) φ' ψ' P.hbar (bulkLift X.bulkWords) (X.wallCoreFamily j) N
          L := by
  have hG' := withStep_compatible hG
  let M := Finite.vertexBound P X.bulkFamily
  -- the couplings without the words with only letters `e`
  let g : G.withStep.SpaceAt P (h+0+(t+1)) :=
    ⟨_, Family.value_mem X.bulk_homogeneous X.bulk_small⟩
  let δ : FiniteCoupling G.withStep A P := ⟨_, _, X.wallCore_presents j⟩
  have h1 : Presents G.withStep A P ((X.wallCoreFamily j).addZero X.wallPure) δ.val :=
    ⟨(X.wallCore_presents j).homogeneous.addZero X.wallPure_homogeneous,
      Sum.forall.mpr ⟨(X.wallCore_presents j).small, fun _ => .inl (zero_mem _)⟩,
      Family.value_addZero _ _ _⟩
  have h2 (φ : TestField G.withStep.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :
      q.coupling φ ψ X.bulk (X.wall j) L = q.family (G := G.withStep) φ ψ P.hbar
        ((bulkLift X.bulkWords).add X.bulkPure) ((X.wallCoreFamily j).add X.wallPure) M L :=
    q.coupling_eq φ ψ hG' hA hd one_pos X.bulkFamily_homogeneous X.bulkFamily_small rfl
      (X.wall_presents j) le_rfl hL
  have h3 (φ : TestField G.withStep.odd (h+0) (t+1) σ J) (ψ : TestField A.odd h t σ J) :
      q.family (G := G.withStep) φ ψ P.hbar ((bulkLift X.bulkWords).addZero X.bulkPure)
        ((X.wallCoreFamily j).addZero X.wallPure) M L = q.family (G := G.withStep) φ ψ P.hbar
          (bulkLift X.bulkWords) (X.wallCoreFamily j) N L :=
    (q.coupling_eq φ ψ hG' hA hd one_pos (g := g) (X.bulk_homogeneous.addZero
      X.bulkPure_homogeneous) (Sum.forall.mpr ⟨X.bulk_small, fun _ => zero_mem _⟩)
        (Family.value_addZero _ _ _) h1 le_rfl hL).symm.trans
      (q.coupling_eq φ ψ hG' hA hd one_pos X.bulk_homogeneous X.bulk_small rfl
        (X.wallCore_presents j) hN hL)
  rw [h2, h2, family_sub_pure hφ ψ ψ' q P.hbar X.bulk_partnerFree (X.wall_partnerFree j)
    X.bulkPure_letter X.wallPure_letter, h3, h3]

end Defect.Intrinsic.Wall
end HTProof.Pairing
end

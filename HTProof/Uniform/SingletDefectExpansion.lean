module

public import HTProof.Uniform.SingletDefectBracket
public import HTProof.Uniform.SingletDefectScale

/-!
# The sums over the graphs with a defect and with fields without indices

Layer F, for statements M3, M6 and M8 of `SPEC.md`, section 8. As in `DefectExpansion.lean` the graphs with vertices in
the bulk and on the defect are summed as formal sums, here as functions of the number `m` of the new words and of the
number `n` of the singlets among them (`TraceFamily.singletMixedExpansion`). The whole sum over the graphs of the bulk
theory, of the theory on the defect and with vertices of both kinds is `TraceFamily.singletDefectSum`.

* `singletDefectSum_value`: for a finite set of indices with one index of the type `o` and an even `κ` the sum for the
  words in the entries of the matrices, with the loop parameter `κ²`, is the sum over `m` and `n` of the values of the
  coefficients for the exponent `2m - n`. This holds for every function of the graphs, in particular for the regulated
  sums, for their limits and for the anomalies.
* `defectSum_scale`: if the components of the test fields for the singlets are multiplied by a number `c`, the part with
  `n` singlets gets the factor `c^n`.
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

variable {ι ι' C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s n : ℕ} {q : Types ι C}
  {q' : Types ι' C} {τ : I → C} [Fintype I] {R : Type} [Ring R] [Algebra ℂ R] (o : C)

/-! ## Definitions -/

section Definitions

variable (G : PairingData ι (h+r) (t+s)) (A : PairingData ι' h t) (f : TraceFamily q (h+r) (Coeff C R))
  (f' : TraceFamily (defectTypes q q' r) h (Coeff C R))

/-- **The formal sum over the graphs with vertices of both kinds** and fewer than `N` vertices, as a function of the
number of the new words and of the number of the singlets among them. The factors are those of
`TraceFamily.mixedExpansion`. -/
def TraceFamily.singletMixedExpansion (F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd)
    (h+r) (t+s) σ J) (χ : Orientation) (N : ℕ) : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C R) :=
  ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → f.Index ⊕ f'.Index,
    if hD : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty then
      ∑ p, Finsupp.single (cycleCount (newWords p (nextAll ((jointTraces f f').word ∘ e))),
        singlets o ((q.sum q').src ∘ labels (lists ((jointTraces f f').word ∘ e)) ∘ freeLabel p))
          (defectSurfaceTerm G A F (Defect.marked e) hD.1 hD.2 χ ((jointTraces f f').word ∘ e)
            ((jointTraces f f').parity ∘ e) ((jointTraces f f').coeff ∘ e) p)
    else 0

variable {G A} (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The sum over all graphs of a theory with a defect** and fewer than `N` vertices, as a function of the number of
the new words and of the number of the singlets among them. The functions `w` and `v` of the graphs and the signs are
those of `TraceFamily.defectSum`. -/
def TraceFamily.singletDefectSum (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ)
    (χ : Orientation) (N : ℕ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  evaluateParts (IntegralSum.value w) (f.singletExpansion o (Names.self G) φ (s' (h+r+(t+s))) N) +
    evaluateParts (IntegralSum.value w) (f'.singletExpansion (G := theory G.odd A r) o (Names.defect G A)
      (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (s' (h+t)) N) +
    evaluateParts (Series.eval v) (f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) χ N)

end Definitions

variable {G : PairingData ι (h+r) (t+s)} {A : PairingData ι' h t} {f : TraceFamily q (h+r) (Coeff C R)}
  {f' : TraceFamily (defectTypes q q' r) h (Coeff C R)}

/-! ## Values -/

section Values

omit [LinearOrder σ] [Fintype σ] [Fintype I] in
theorem eval_singletSum (κ : Subalgebra.center ℂ R) (N : C → ℕ) (v : Diagram h t r s → ℂ)
    (y : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C R)) :
    Series.eval v (singletSum o κ N y) = singletTotal o κ N (evaluateParts (Series.eval v) y) := by
  refine LinearMap.congr_fun (f := (Series.eval v).comp (singletSum o κ N))
    (g := (singletTotal o κ N).comp (evaluateParts (Series.eval v))) (Finsupp.lhom_ext fun x s => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluateParts_single, singletSum, singletTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, eval_mapSum]

variable {o} (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
  (hq : Opposite q G) (hq' : Opposite q' A) (hs : SingletType q o) (hs' : SingletType q' o) (hτ : sizes τ o = 1)
  (κ : Subalgebra.center ℂ R)
include hq hq' hs hs' hτ

/-- **M3 with singlets, for one graph with a defect.** The sum over all indices of the terms of a matching for the
words in the entries of the matrices is the term for the words without indices, with the value of the coefficient for
the exponent of the new words. -/
theorem sum_singletDefectTerm (F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J)
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    (hx : ∀ v, (x v).Alone o) (hc : ∀ v, Allowed o ((x v).exponent o) (c v)) (p : Matching (owner (lists x))) :
    ∑ y : ∀ v, Typed τ ((q.sum q').src ∘ (x v).label), term D hD hu (G.matrices q τ) (A.matrices q' τ) F χ
      ((κ : R) ^ 2) (fun v => (x v).entry (Names.joint G A) (y v)) u
        (fun v => singletWeight κ (sizes τ) o ((x v).exponent o) (c v)) p =
      mapSum (singletWeight κ (sizes τ) o (exponent o ((q.sum q').src ∘ labels (lists x) ∘ freeLabel p)
        (newWords p (nextAll x)))) (defectSurfaceTerm G A F D hD hu χ x u c p) := by
  by_cases hp : (graph p).Connected ∧ 0 < (unused p).card
  swap
  · rw [show defectSurfaceTerm G A F D hD hu χ x u c p = 0 from dite_eq_right hp, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hp
  refine (sum_term_of F hq hq' ((κ : R) ^ 2) D hD hu χ x u _ p hp.1 hp.2).trans (Eq.trans ?_
    (mapSum_defectSurfaceTerm F _ D hD hu χ x u c p hp.1 hp.2).symm)
  by_cases hz : ∏ d ∈ p.val, jointPair G A (internal (owner (lists x)) D d) (labels (lists x) (ofLex d).1)
      (labels (lists x) (ofLex d).2) = 0
  · rw [hz, zero_smul, zero_smul]
  have ho (d) (hd : d ∈ p.val) := opposite_jointPair hq hq' _ _ _ (Finset.prod_ne_zero_iff.mp hz d hd)
  have h1 := weight_singlets p hx (singletType_sum hs hs') ho hτ hp.1 κ
    (degree (Sum.elim G.odd A.odd) ∘ lists x) u hc
  refine congrArg (_ • ·) (congrArg (_ • ·) (congrArg (traceSum _ _) (funext fun y => ?_)))
  exact congrArg _ h1

variable (hf : f.Singlet o) (hf' : f'.Singlet o)
include hf hf'

/-- **M3 with singlets for the graphs with vertices of both kinds.** The formal sum for the words in the entries of the
matrices is the sum over the numbers of words and singlets of the values of the coefficients. -/
theorem TraceFamily.singletMixedExpansion_eq (P : Parameters R) (χ : Orientation) (N : ℕ) :
    Finite.mixedSum φ ψ ((κ : R) ^ 2) (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
      (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) χ N =
        singletSum o κ (sizes τ) (f.singletMixedExpansion o G A f' (ambientTest _ _ φ ψ) χ N) := by
  have h1 (x : ℕ × ℕ) (y : Mixed h t r s σ (Coeff C R)) :
      singletSum o κ (sizes τ) (Finsupp.single x y) = mapSum (singletWeight κ (sizes τ) o (2 * x.1 - x.2)) y := by
    rw [singletSum, Finsupp.lsum_single]
  have hj := jointTraces_singlet hf hf'
  rw [TraceFamily.singletMixedExpansion, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finite.mixedOrder, map_smul, map_sum]
  refine congrArg (_ • ·) (Eq.trans (sum_jointIndex (τ := τ) (G := G) (A := A) P _)
    (Finset.sum_congr rfl fun u _ => ?_))
  refine (Finset.sum_congr rfl fun y _ => mixedTuple_joint_of φ ψ P _ _ _ χ u y).trans ?_
  have h2 (v) : Sum.elim (f.singletCoeff o κ (sizes τ)) (f'.singletCoeff o κ (sizes τ)) (u v) =
      singletWeight κ (sizes τ) o (((jointTraces f f').word (u v)).exponent o) ((jointTraces f f').coeff (u v)) := by
    rcases u v with i | i
    · rfl
    · change singletWeight κ (sizes τ) o _ (f'.coeff i) =
        singletWeight κ (sizes τ) o ((defectTrace (f'.word i)).exponent o) (f'.coeff i)
      rw [defectTrace_exponent]
  simp only [h2]
  by_cases hD : (Defect.marked u).Nonempty ∧ (Defect.marked u)ᶜ.Nonempty
  · rw [dite_eq_left hD, map_sum]
    refine (Finset.sum_congr rfl fun y _ => dite_eq_left hD).trans (Eq.symm ?_)
    exact Eq.trans (Finset.sum_congr rfl fun p _ => (h1 _ _).trans (sum_singletDefectTerm hq hq' hs hs' hτ κ
      (ambientTest _ _ φ ψ) (Defect.marked u) hD.1 hD.2 χ ((jointTraces f f').word ∘ u) ((jointTraces f f').parity ∘ u)
        ((jointTraces f f').coeff ∘ u) (fun v => (hj (u v)).1) (fun v => (hj (u v)).2) p).symm) Finset.sum_comm
  · rw [dite_eq_right hD, map_zero]
    exact Finset.sum_eq_zero fun y _ => dite_eq_right hD

/-- **M3 with singlets and a defect: the values of the sums over the graphs.** For every finite set of indices with
one index of the type `o`, every even `κ` and all functions of the graphs the sum for the words in the entries of the
matrices, with the loop parameter `κ²`, is the sum over the numbers `m` of words and `n` of singlets of the values of
the coefficients for the exponent `2m - n`. -/
theorem TraceFamily.singletDefectSum_value (P : Parameters R) (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ)
    (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    singletTotal o κ (sizes τ) (f.singletDefectSum o f' φ ψ w v s' χ N) =
      Finite.pureSum φ ψ ((κ : R) ^ 2) (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
        (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) w s' N +
        Series.eval v (Finite.mixedSum φ ψ ((κ : R) ^ 2)
          (f.expandWith (Names.self G) (f.singletCoeff o κ (sizes τ)))
            (f'.expandWith (Names.defect G A) (f'.singletCoeff o κ (sizes τ))) χ N) := by
  rw [TraceFamily.singletDefectSum, map_add, map_add, ← value_singletSum, ← value_singletSum, ← eval_singletSum,
    ← TraceFamily.singletMixedExpansion_eq φ ψ hq hq' hs hs' hτ κ hf hf' P χ N,
    ← f.singletExpansion_eq κ (F := G.matrices q τ) (Names.self G) φ (Names.self_respects G τ) hq hs hτ hf,
    ← f'.singletExpansion_eq (G := theory G.odd A r) κ (F := theory (G.matrices q τ).odd (A.matrices q' τ) r)
      (Names.defect G A) _ (Names.defect_respects G A) (opposite_theory hq') (singletType_defect hs hs') hτ hf']
  rfl

end Values

/-! ## Multiples of the components for the singlets -/

section Scale

variable (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J) (c : ℂ)

/-- The number for every letter: `c` for a singlet and `1` for the other letters. -/
abbrev letterScale {ι : Type} {q : Types ι C} (c : ℂ) (y : Entry q τ) : ℂ := if q.src y.1.1 = o then c else 1

omit [Fintype I] in
theorem letterScale_joint (y : Entry (q.sum q') τ) : Sum.elim (letterScale (τ := τ) (q := q) o c)
    (letterScale (τ := τ) (q := q') o c) (splitEntry y) = letterScale o c y := by
  obtain ⟨⟨i | i, p, p'⟩, hy⟩ := y <;> rfl

omit [Fintype I] in
theorem letterScale_defect (y : Entry (defectTypes q q' r) τ) :
    Sum.elim (fun j => letterScale (τ := τ) (q := q) o c j.1) (letterScale (τ := τ) (q := q') o c) (labelEntry y) =
      letterScale o c y := by
  obtain ⟨⟨⟨i, b⟩ | i, p, p'⟩, hy⟩ := y <;> rfl

variable {o c}

/-- **The factor `c^n` for `n` singlets**, for one graph with vertices of both kinds. -/
theorem defectSurfaceTerm_scale {F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J}
    {z : Entry q τ ⊕ Entry q' τ → ℂ} (hz : ∀ y : Entry (q.sum q') τ, z (splitEntry y) = letterScale o c y)
    {v : Diagram h t r s → ℂ} (hv : HomogeneousValue v) (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty)
    (χ : Orientation) (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (a : Fin (n + 1) → ℕ) (b : Fin (n + 1) → Coeff C R)
    (p : Matching (owner (lists x))) : Series.eval v (defectSurfaceTerm G A (F.scale z) D hD hu χ x a b p) =
      c ^ singlets o ((q.sum q').src ∘ labels (lists x) ∘ freeLabel p) •
        Series.eval v (defectSurfaceTerm G A F D hD hu χ x a b p) := by
  unfold defectSurfaceTerm
  split_ifs with hp
  swap
  · rw [map_zero, smul_zero]
  dsimp only
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (traceSum_map _ _ (Series.eval v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (Series.eval v).toAddMonoidHom _).symm))
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (traceSum_smul _ _ _ _)
  refine (eval_polynomial_scale F z D hD hu _ _ _ _ _ _ _ _ _ hv).trans (congrArg (· • _) ?_)
  refine (Finset.prod_congr rfl fun x _ => hz _).trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- The factor `c^n` for the sum over the graphs with vertices of both kinds. -/
theorem TraceFamily.mixedExpansion_scale {F : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd)
    (h+r) (t+s) σ J} {z : Entry q τ ⊕ Entry q' τ → ℂ}
    (hz : ∀ y : Entry (q.sum q') τ, z (splitEntry y) = letterScale o c y) {v : Diagram h t r s → ℂ}
    (hv : HomogeneousValue v) (χ : Orientation) (N : ℕ) :
    evaluateSum (Series.eval v) (f.mixedExpansion G A f' (F.scale z) χ N) =
      scaleSinglets c (evaluateParts (Series.eval v) (f.singletMixedExpansion o G A f' F χ N)) := by
  unfold TraceFamily.mixedExpansion TraceFamily.singletMixedExpansion
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  split_ifs with hD
  · simp only [map_sum, evaluateSum_single, evaluateParts_single, scaleSinglets_single]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [defectSurfaceTerm_scale hz hv, ← Finsupp.smul_single]
  · simp only [map_zero]

/-- **The factor `c^n` for `n` singlets**, for the whole sum over the graphs of a theory with a defect. If the
components of both test fields for the singlets are multiplied by `c`, the sum over the graphs is the sum over `n` of
`c^n` times its part with `n` singlets. -/
theorem TraceFamily.defectSum_scale {w : ∀ {H T : ℕ}, TestIntegral H T → ℂ}
    (hw : TestIntegral.IsLinear (H := h+r) (T := t+s) w) (hw' : TestIntegral.IsLinear (H := h) (T := t) w)
    {v : Diagram h t r s → ℂ} (hv : HomogeneousValue v) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    f.defectSum (φ.scale (letterScale o c)) (ψ.scale (letterScale o c)) f' w v s' χ N =
      scaleSinglets c (f.singletDefectSum o f' φ ψ w v s' χ N) := by
  rw [TraceFamily.defectSum, TraceFamily.singletDefectSum, map_add, map_add, ambientTest_scale, test_scale,
    TraceFamily.expansion_scale (e := Names.self G) (t := c) (o := o) (fun _ => rfl) hw,
    TraceFamily.expansion_scale (G := theory G.odd A r) (e := Names.defect G A) (letterScale_defect o c) hw',
    TraceFamily.mixedExpansion_scale (letterScale_joint o c) hv]

end Scale

end HTProof.Uniform
end

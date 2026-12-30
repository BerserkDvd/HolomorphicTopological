module

public import HTProof.Uniform.MesonExpansion
public import HTProof.Uniform.SingletDefectExpansion

/-!
# The sums over the graphs with a defect and with mesons

Layer F, for statements M3, M6 and M9 of `SPEC.md`, section 8. As in `DefectExpansion.lean` the graphs with vertices in
the bulk and on the defect are summed as formal sums, here as functions of the number `m` of the new words, after they
are cut into mesons, and of the number `n` of the mesons among them (`TraceFamily.mesonMixedExpansion`). The whole sum
over the graphs of the bulk theory, of the theory on the defect and with vertices of both kinds is
`TraceFamily.mesonDefectSum`.

* `mesonDefectSum_value`: for a finite set of indices with one index of the type `f` and an even `ħ` the sum for the
  words in the entries of the matrices is the sum over `m` and `n` of the values of the coefficients. This holds for
  every function of the graphs, in particular for the regulated sums, for their limits and for the anomalies.
* `mesonDefectSum_colour`: on the test fields for block matrices in which the index of the type `f` is not repeated,
  with the factor `c` for letters with rows of the type `f`, the part with `b` words without the type `f` and `n` mesons
  gets the factor `(j + 1)^b c^n` for `j + 1` blocks.
* `mesonDefectSum_sorted`: the mesons are among the words, there is at least one word, and `ν_f` does not occur.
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

variable {ι κ C I σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] {h t r s : ℕ} {q : Types ι C} {q' : Types κ C}
  {τ : I → C} [Fintype I] {R : Type} [Ring R] [Algebra ℂ R]

/-! ## Definitions -/

section Definitions

variable (f : C) (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (F : TraceFamily q (h+r) (Coeff C R))
  (F' : TraceFamily (defectTypes q q' r) h (Coeff C R))

/-- **The formal sum over the graphs with vertices of both kinds** and fewer than `N` vertices, as a function of the
number of the new words, after they are cut into mesons, and of the number of the mesons among them. The factors are
those of `TraceFamily.mixedExpansion`. -/
def TraceFamily.mesonMixedExpansion (Φ : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd)
    (h+r) (t+s) σ J) (χ : Orientation) (N : ℕ) : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C R) :=
  ∑ k ∈ Finset.range (N - 2), (Nat.factorial (k + 2) : ℂ)⁻¹ • ∑ e : Fin (k + 2) → F.Index ⊕ F'.Index,
    if hD : (Defect.marked e).Nonempty ∧ (Defect.marked e)ᶜ.Nonempty then
      ∑ p : Matching (owner (lists ((jointTraces F F').word ∘ e))), Finsupp.single (mesonKey (q.sum q') f
        (labels (lists ((jointTraces F F').word ∘ e)) ∘ freeLabel p)
          (newWords p (nextAll ((jointTraces F F').word ∘ e))))
            (mapSum (foldAt f (withStop (rowsOf (q.sum q') f (labels (lists ((jointTraces F F').word ∘ e)) ∘
              freeLabel p)) (newWords p (nextAll ((jointTraces F F').word ∘ e))) - 1))
                (defectSurfaceTerm G A Φ (Defect.marked e) hD.1 hD.2 χ ((jointTraces F F').word ∘ e)
                  ((jointTraces F F').parity ∘ e) ((jointTraces F F').coeff ∘ e) p))
    else 0

variable {G A} (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The sum over all graphs of a theory with a defect** and fewer than `N` vertices, as a function of the number of
the new words, after they are cut into mesons, and of the number of the mesons among them. The functions `w` and `v` of
the graphs and the signs are those of `TraceFamily.defectSum`. -/
def TraceFamily.mesonDefectSum (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ) (s' : ℕ → ℕ → ℂ)
    (χ : Orientation) (N : ℕ) : ℕ × ℕ →₀ Response σ (Coeff C R) :=
  evaluateParts (IntegralSum.value w) (F.mesonExpansion f (Names.self G) φ (s' (h+r+(t+s))) N) +
    evaluateParts (IntegralSum.value w) (F'.mesonExpansion (G := theory G.odd A r) f (Names.defect G A)
      (test (G.matrices q τ).odd (A.matrices q' τ) φ ψ) (s' (h+t)) N) +
    evaluateParts (Series.eval v) (F.mesonMixedExpansion f G A F' (ambientTest _ _ φ ψ) χ N)

end Definitions

variable {f : C} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t} {F : TraceFamily q (h+r) (Coeff C R)}
  {F' : TraceFamily (defectTypes q q' r) h (Coeff C R)}

/-- There is no term if no letter remains. -/
theorem defectSurfaceTerm_empty {n : ℕ} (Φ : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd)
    (h+r) (t+s) σ J) (D : Finset (Fin (n + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (n + 1) → TraceWord (q.sum q') (h+r)) (u : Fin (n + 1) → ℕ) (c : Fin (n + 1) → Coeff C R)
    {p : Matching (owner (lists x))} (hk : ¬0 < (unused p).card) : defectSurfaceTerm G A Φ D hD hu χ x u c p = 0 :=
  dite_eq_right fun h => hk h.2

/-! ## Values -/

section Values

omit [LinearOrder σ] [Fintype σ] [Fintype I] in
theorem eval_mesonSum (P : Parameters R) (N : C → ℕ) (v : Diagram h t r s → ℂ)
    (y : ℕ × ℕ →₀ Mixed h t r s σ (Coeff C R)) :
    Series.eval v (mesonSum f P N y) = mesonTotal f P N (evaluateParts (Series.eval v) y) := by
  refine LinearMap.congr_fun (f := (Series.eval v).comp (mesonSum f P N))
    (g := (mesonTotal f P N).comp (evaluateParts (Series.eval v))) (Finsupp.lhom_ext fun x s => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluateParts_single, mesonSum, mesonTotal, Finsupp.lsum_single,
    Finsupp.lsum_single, eval_mapSum]

variable (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)
  (hq : Opposite q G) (hq' : Opposite q' A) (hτ : sizes τ f = 1) (P : Parameters R)
include hτ

/-- For one index of the type `f` it does not matter for the values whether the new words are cut into mesons. -/
theorem TraceFamily.mesonSum_mixed (Φ : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd)
    (h+r) (t+s) σ J) (χ : Orientation) (N : ℕ) : mesonSum f P (sizes τ) (F.mesonMixedExpansion f G A F' Φ χ N) =
      boundarySum P (sizes τ) (F.mixedExpansion G A F' Φ χ N) := by
  rw [TraceFamily.mesonMixedExpansion, TraceFamily.mixedExpansion]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  split_ifs with hD
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hk : 0 < (unused p).card
    · exact mesonSum_foldAt P hτ hk _ _ _
    · rw [defectSurfaceTerm_empty Φ _ hD.1 hD.2 χ _ _ _ hk, map_zero, Finsupp.single_zero, Finsupp.single_zero,
        map_zero, map_zero]
  · rw [map_zero, map_zero]

include hq hq'

/-- **M3 with a defect and mesons: the values of the sums over the graphs.** For every finite set of indices with one
index of the type `f`, every even `ħ` and all functions of the graphs the sum for the words in the entries of the
matrices is the sum over the numbers of words and mesons of the values of the coefficients. -/
theorem TraceFamily.mesonDefectSum_value (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ)
    (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    mesonTotal f P (sizes τ) (F.mesonDefectSum f F' φ ψ w v s' χ N) =
      Finite.pureSum φ ψ P.hbar (F.expand (Names.self G) P) (F'.expand (Names.defect G A) P) w s' N +
        Series.eval v (Finite.mixedSum φ ψ P.hbar (F.expand (Names.self G) P)
          (F'.expand (Names.defect G A) P) χ N) := by
  rw [TraceFamily.mesonDefectSum, map_add, map_add, ← value_mesonSum, ← value_mesonSum, ← eval_mesonSum,
    TraceFamily.mesonSum_mixed hτ P, ← TraceFamily.mixedExpansion_eq φ ψ hq hq' P χ N,
    ← F.mesonExpansion_eq (F := G.matrices q τ) (Names.self G) φ (Names.self_respects G τ) hq hτ P,
    ← F'.mesonExpansion_eq (G := theory G.odd A r) (F := theory (G.matrices q τ).odd (A.matrices q' τ) r)
      (Names.defect G A) _ (Names.defect_respects G A) (opposite_theory hq') hτ P]
  rfl

end Values

/-! ## What holds for all sums -/

section Sorted

omit [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype I] in
theorem atOne_eval (v : Diagram h t r s → ℂ) (j : ℕ) (y : Mixed h t r s σ (Coeff C R)) :
    (Coeff.atOne f).toLinearMap.lTensor _ (Series.eval v (mapSum (foldAt f j) y)) =
      Series.eval v (mapSum (foldAt f j) y) := by
  rw [eval_mapSum, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, atOne_foldAt]

/-- **The sums over all graphs of a theory with a defect** have the properties of `sortedMesons`, for all functions of
the graphs. -/
theorem TraceFamily.mesonDefectSum_sorted (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J)
    (ψ : TestField (A.matrices q' τ).odd h t σ J) (w : ∀ {H T : ℕ}, TestIntegral H T → ℂ) (v : Diagram h t r s → ℂ)
    (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    F.mesonDefectSum f F' φ ψ w v s' χ N ∈ sortedMesons f R (Grassmann σ) := by
  refine add_mem (add_mem (F.mesonExpansion_sorted _ _ _ _ _)
    (F'.mesonExpansion_sorted (G := theory G.odd A r) _ _ _ _ _)) ?_
  unfold TraceFamily.mesonMixedExpansion
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
  split_ifs with hD
  · rw [map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [evaluateParts_single]
    by_cases hk : 0 < (unused p).card
    · exact single_mem_sortedMesons hk _ _ (atOne_eval v _ _)
    · rw [defectSurfaceTerm_empty _ _ hD.1 hD.2 χ _ _ _ hk, map_zero, map_zero, Finsupp.single_zero]
      exact zero_mem _
  · rw [map_zero]
    exact zero_mem _

end Sorted

/-! ## Block matrices -/

section Colour

variable {K : Type} {χ₀ : K → C} {j l : ℕ}

omit [Fintype I] in
/-- A diagonal block of an entry of both kinds. -/
theorem sumLetters_colour (x : Entry (q.sum q') (colourTypes f τ χ₀ j)) :
    sumLetters unblockColour unblockColour (splitEntry x) = (unblockColour x).map splitEntry := by
  refine Eq.trans ?_ (sumLetters_entry (toBlock x))
  obtain ⟨⟨i | i, p, p'⟩, hx⟩ := x <;> rfl

omit [Fintype I] in
/-- A diagonal block of an entry on the defect. -/
theorem defectLetters_colour (x : Entry (defectTypes q q' r) (colourTypes f τ χ₀ j)) :
    defectLetters unblockColour unblockColour (labelEntry x) = (unblockColour x).map labelEntry := by
  refine Eq.trans ?_ (defectLetters_entry (toBlock x))
  obtain ⟨⟨⟨i, b⟩ | i, p, p'⟩, hx⟩ := x <;> rfl

variable [Fintype K]
  {Φ : TestField (Sum.elim (G.matrices q τ).odd (A.matrices q' τ).odd) (h+r) (t+s) σ J}
  {Φ' : TestField (Sum.elim (G.matrices q (colourTypes f τ χ₀ j)).odd (A.matrices q' (colourTypes f τ χ₀ j)).odd)
    (h+r) (t+s) σ J} {v : Diagram h t r s → ℂ}

/-- The factor for one graph with vertices of both kinds: the number of the blocks for every new word without the type
`f`. -/
theorem defectSurfaceTerm_colour (hΦ : Φ'.ExtendsByZero Φ (sumLetters unblockColour unblockColour)) (hv : ZeroAtZero v)
    (D : Finset (Fin (l + 1))) (hD : D.Nonempty) (hu : Dᶜ.Nonempty) (χ : Orientation)
    (x : Fin (l + 1) → TraceWord (q.sum q') (h+r)) (a : Fin (l + 1) → ℕ) (c : Fin (l + 1) → Coeff C R)
    (p : Matching (owner (lists x))) : Series.eval v (defectSurfaceTerm G A Φ' D hD hu χ x a c p) =
      ((j + 1 : ℕ) : ℂ) ^ withoutStop (rowsOf (q.sum q') f (labels (lists x) ∘ freeLabel p)) (newWords p (nextAll x)) •
        Series.eval v (defectSurfaceTerm G A Φ D hD hu χ x a c p) := by
  unfold defectSurfaceTerm
  split_ifs with hp
  swap
  · rw [map_zero, smul_zero]
  dsimp only
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  refine (traceSum_map _ _ (Series.eval v).toAddMonoidHom _).trans (Eq.trans ?_
    (congrArg (_ • ·) (traceSum_map _ _ (Series.eval v).toAddMonoidHom _).symm))
  refine traceSum_colour _ _ _ _ (fun y' y h1 => ?_) fun y' i h1 => ?_
  · have h2 (j) : sumLetters unblockColour unblockColour ((splitEntry ∘ y') j) = some ((splitEntry ∘ y) j) := by
      rw [Function.comp_apply, sumLetters_colour, h1]
      rfl
    exact congrArg (Series.eval v) (polynomial_extends D hD hu _ _ _ _ _ _ _ _ hΦ h2)
  · have h2 : sumLetters unblockColour unblockColour ((splitEntry ∘ y') i) = none := by
      rw [Function.comp_apply, sumLetters_colour, h1]
      rfl
    exact eval_polynomial_zero D hD hu _ _ _ _ _ _ _ _ hv (hΦ.zero _ h2)

/-- The factor `(j + 1)^b c^n` for the sum over the graphs with vertices of both kinds. -/
theorem TraceFamily.mesonMixedExpansion_colour {c : ℂ} {z : Entry q τ ⊕ Entry q' τ → ℂ}
    (hz : ∀ y : Entry (q.sum q') τ, z (splitEntry y) = letterScale f c y)
    (hΦ : Φ'.ExtendsByZero (Φ.scale z) (sumLetters unblockColour unblockColour)) (hv : ZeroAtZero v)
    (hv' : HomogeneousValue v) (χ : Orientation) (N : ℕ) :
    evaluateParts (Series.eval v) (F.mesonMixedExpansion f G A F' Φ' χ N) =
      scaleMesons (j + 1) c (evaluateParts (Series.eval v) (F.mesonMixedExpansion f G A F' Φ χ N)) := by
  unfold TraceFamily.mesonMixedExpansion
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  split_ifs with hD
  · simp only [map_sum, evaluateParts_single, eval_mapSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    let i := labels (lists ((jointTraces F F').word ∘ e)) ∘ freeLabel p
    have h1 : singlets f ((q.sum q').src ∘ labels (lists ((jointTraces F F').word ∘ e)) ∘ freeLabel p) =
        stops (rowsOf (q.sum q') f i) := singlets_rowsOf i
    rw [scaleMesons_single, mesonKey_sub, mesonKey_snd, defectSurfaceTerm_colour hΦ hv, map_smul,
      defectSurfaceTerm_scale hz hv', map_smul, h1, Finsupp.smul_single, smul_smul]
  · simp only [map_zero]

variable (φ : TestField (G.matrices q τ).odd (h+r) (t+s) σ J) (ψ : TestField (A.matrices q' τ).odd h t σ J)

/-- **The factor `(j + 1)^b c^n` for `b` words without the type `f` and `n` mesons**, for the whole sum over the graphs
of a theory with a defect, on the test fields for block matrices with `j + 1` blocks in which the index of the type `f`
is not repeated. -/
theorem TraceFamily.mesonDefectSum_colour {w : ∀ {H T : ℕ}, TestIntegral H T → ℂ}
    (hw : TestIntegral.IsLinear (H := h+r) (T := t+s) w) (hw' : TestIntegral.IsLinear (H := h) (T := t) w)
    (hv : ZeroAtZero v) (hv' : HomogeneousValue v) (c : ℂ) (s' : ℕ → ℕ → ℂ) (χ : Orientation) (N : ℕ) :
    F.mesonDefectSum f F' (colourField f χ₀ j c φ) (colourField f χ₀ j c ψ) w v s' χ N =
      scaleMesons (j + 1) c (F.mesonDefectSum f F' φ ψ w v s' χ N) := by
  have h1 := colourField_extends (f := f) χ₀ j c φ
  have h2 := colourField_extends (f := f) χ₀ j c ψ
  have h3 := test_extends h1 h2
  have h4 := ambientTest_extends h1 h2
  rw [test_scale] at h3
  rw [ambientTest_scale] at h4
  have h5 := F'.mesonExpansion_colour (G := theory G.odd A r) (Names.defect G A) (Names.defect G A)
    (letterScale_defect f c) h3 defectLetters_colour hw' (s' (h+t)) N
  rw [TraceFamily.mesonDefectSum, TraceFamily.mesonDefectSum, map_add, map_add, mesonExpansion_colourField χ₀ j c φ hw,
    h5, TraceFamily.mesonMixedExpansion_colour (letterScale_joint f c) h4 hv hv']

end Colour

end HTProof.Uniform
end

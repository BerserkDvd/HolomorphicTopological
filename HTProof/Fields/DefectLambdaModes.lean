module

public import HTProof.Fields.DefectRealize

/-!
# Test forms which select a normal derivative for each letter

Layer F, for statement F3 of `SPEC.md` with a defect (section 7). A polynomial in the momenta of `n`
letters in the bulk acts on test forms. This file gives test forms which select the coefficient of
one monomial in the normal momenta (`DefectLambdaDetect.lean`). Let `b i` be a multi-index of the
normal directions for each letter `i`. The function `mode` of the letter `i` is a plane wave with a
cutoff along the defect. Of its normal derivatives on the defect only the one with the multi-index
`b i` is not zero. So a product of derivatives of these functions is zero on the defect, unless its
normal part is given by `b` (`mode_product`).
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

variable (v : Fin n) (p : Fin n × Fin h → ℂ) (b : Fin n → Fin r → ℕ)

/-- The function of the letter `i`: its normal derivative with the multi-index `b i` is on the
defect the plane wave `testMode` with a cutoff, and its other normal derivatives are zero there. -/
def mode (t s : ℕ) (i : Fin n) : Space (h+r) (t+s) → ℂ :=
  Normal.extend (b i) (testMode v p t i) ∘ Defect.split h t r s

/-- The function `mode` is smooth. -/
theorem mode_diff (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (mode v p b t s i) :=
  (Normal.extend_smooth _ (mode_smooth _ _ _)).comp (Defect.split h t r s).contDiff

/-- The function `mode` has compact support. -/
theorem mode_support (i : Fin n) : HasCompactSupport (mode v p b t s i) :=
  (Normal.extend_compact _ (mode_compact _ _ _)).comp_isClosedEmbedding
    (Defect.split h t r s).toHomeomorph.isClosedEmbedding

/-- **The test form with the functions `mode` at the letters.** The differentials along the defect
are at the letter `v`. -/
def test (t s : ℕ) : Probe n h t r s :=
  ⟨_,separated_test _ (rootVolume v h t r s) (Fin.pos v)
    (mode_diff v p b) (mode_support v p b)⟩

variable (d : Fin n × Fin (h+r) →₀ ℕ)

/-- A derivative of the function `mode` of the letter `i` at a point of the defect is zero, unless
its normal part is `b i`. Then it is the derivative along the defect of the plane wave of this
letter. -/
theorem mode_letter (i : Fin n) (z : Space h t) :
    letterWord (Normal.indices (fun j => d (i,j))) (mode v p b t s i) (embedPoint r s z) =
      if b i = normalIndex d i then
        letterWord (Normal.indices (fun j => tangentIndex d (i,j))) (testMode v p t i) z
      else 0 := by
  rw [jet_trace (mode_diff v p b i),mode,Function.comp_assoc,
    show (⇑(Defect.split h t r s) ∘ ⇑(Defect.split h t r s).symm) = id from
      funext fun x => (Defect.split h t r s).apply_symm_apply x,Function.comp_id,
    Normal.trace_extend _ _ (mode_smooth _ _ _)]
  change letterWord _ (if b i = normalIndex d i then testMode v p t i else 0) z = _
  split
  · rfl
  · rw [letterWord_zero]; rfl

/-- **A product of derivatives of the functions `mode` at a point of the defect**, given by the
exponents `d` of a monomial. It is zero unless the normal part of `d` is `b`, and otherwise the
product of the derivatives of the plane waves along the defect. -/
theorem mode_product (z : Space h t) :
    multiProduct (mode v p b t s) d (embedPoint r s z) =
      if b = normalIndex d then multiProduct (testMode v p t) (tangentIndex d) z else 0 := by
  simp only [multiProduct,mode_letter]
  split
  · subst b
    simp
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end HTProof.Pairing.Defect.Momentum
end

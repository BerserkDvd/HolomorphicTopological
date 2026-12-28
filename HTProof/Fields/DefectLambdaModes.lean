module

public import HTProof.Fields.DefectRealize

/-!
# Detecting a fixed normal multi-index

Section 7, F3. Use compact extensions selecting the specified
normal jet at each vertex. The surviving tangential integral
is the ordinary compact momentum probe.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

variable (v : Fin n) (p : Fin n × Fin h → ℂ) (b : Fin n → Fin r → ℕ)

def mode (t s : ℕ) (i : Fin n) : Space (h+r) (t+s) → ℂ :=
  Normal.extend (b i) (testMode v p t i) ∘ Defect.split h t r s

theorem mode_diff (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (mode v p b t s i) :=
  (Normal.extend_smooth _ (mode_smooth _ _ _)).comp (Defect.split h t r s).contDiff

theorem mode_support (i : Fin n) : HasCompactSupport (mode v p b t s i) :=
  (Normal.extend_compact _ (mode_compact _ _ _)).comp_isClosedEmbedding
    (Defect.split h t r s).toHomeomorph.isClosedEmbedding

def test (t s : ℕ) : Probe n h t r s :=
  ⟨_,separated_test _ (rootVolume v h t r s) (Fin.pos v)
    (mode_diff v p b) (mode_support v p b)⟩

theorem letter_zero (q : List (Fin h)) : letterWord q (0 : Space h t → ℂ) = 0 := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    have he : (Graph.Defect.holFrame h t).deriv i (0 : Space h t → ℂ) = 0 := by
      funext z
      simp [Frame.deriv]
    change letterWord q ((Graph.Defect.holFrame h t).deriv i (0 : Space h t → ℂ)) = _
    rw [he,ih]

variable (d : Fin n × Fin (h+r) →₀ ℕ)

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
  · rw [letter_zero]; rfl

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

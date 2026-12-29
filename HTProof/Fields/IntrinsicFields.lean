module

public import HTProof.Fields.DefectSeparation

/-!
# The fields on a linear defect which has fields of its own

Layer F, for statement D8 of `SPEC.md`, section 7: the data, and statement F3 for the defect. The
bulk is `ℂ^(h+r) × ℝ^(t+s)` and the defect is `ℂ^h × ℝ^t`. The fields of the bulk have the labels
`ι` and the parities `odd`. The fields of the defect have the labels `κ`, and `A` contains their
parities and pairings.

* `Label ι κ r` lists the letters on the defect: the restrictions of the fields of the bulk with
  their derivatives normal to the defect, and the fields of the defect.
* `theory odd A r` is the free theory on the defect with these letters. Only the fields of the
  defect are paired.
* `Local odd A r` is the space of the interactions on the defect and `Coupling odd A P r` the space
  of the couplings. One word can contain both kinds of letters.
* `test odd A φ ψ` is the test field for all letters on the defect which is given by a test field
  `φ` of the bulk and a test field `ψ` of the defect. `integral odd A φ ψ` is the integral of an
  interaction over the defect.
* `faithful`: an interaction on the defect is zero if its integral vanishes for all `φ` and `ψ`. The
  proof uses the test fields `probe` and `intrinsicProbe`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k : ℕ}

/-- The letters on the defect, without derivatives along the defect: `.inl (i, b)` is the field `i`
of the bulk with the normal derivatives `b`, and `.inr i` is the field `i` of the defect. -/
abbrev Label (ι κ : Type) (r : ℕ) := Jet ι r ⊕ κ

variable (odd : ι → Bool) (A : PairingData κ h t)

/-- **The free theory on the defect.** Its letters are the restrictions of the fields of the bulk,
with all their normal derivatives, and the fields of the defect. Two fields of the defect have the
pairing of `A`, and all other pairings are zero. -/
def theory (r : ℕ) : PairingData (Label ι κ r) h t where
  odd := Sum.elim (fun b => odd b.1) A.odd
  pair
    | .inr i, .inr j => A.pair i j
    | _, _ => 0
  parity := by
    rintro (i|i) (j|j) hne <;> first | exact (hne rfl).elim | exact A.parity i j hne

/-- The propagator on the defect is graded symmetric if the propagator of the fields of the defect
is. -/
theorem compatible (hA : A.fields.Compatible) (r : ℕ) :
    (theory odd A r).fields.Compatible := by
  rintro (i|i) (j|j)
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · exact hA i j

/-- **The interactions on the defect**: the polynomials in the letters on the defect modulo total
derivatives along the defect and constants. The local operators, where nothing is divided out, are
the elements of `Alg (theory odd A r).odd h`. -/
abbrev Local (r : ℕ) := In (theory odd A r).odd h

/-- **The couplings on the defect** with the parameters `P`: the interactions on the defect with
coefficients in the ideal of the parameters, of total parity `h+t`. -/
abbrev Coupling {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (r : ℕ) :=
  (theory odd A r).SpaceAt P (h+t)

/-- The test field for the letters on the defect which is given by a test field `φ` of the bulk and
a test field `ψ` of the defect. Its components for the fields of the bulk are the normal derivatives
of `φ`, restricted to the defect. Both test fields depend on the same Grassmann parameters `σ`. -/
def test (φ : TestField odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
    TestField (theory odd A r).odd h t σ J where
  fn := Sum.elim (restrict odd h t r s φ).fn ψ.fn
  smooth := by rintro (i|i); exact (restrict odd h t r s φ).smooth i; exact ψ.smooth i
  compact := by rintro (i|i); exact (restrict odd h t r s φ).compact i; exact ψ.compact i
  forms := Sum.elim (restrict odd h t r s φ).forms ψ.forms
  params := Sum.elim (restrict odd h t r s φ).params ψ.params
  parity := by rintro (i|i); exact (restrict odd h t r s φ).parity i; exact ψ.parity i

variable (a : Fin (k+1) → Label ι κ r) (p : Fin (k+1) × Fin h → ℂ)

/-- A test field of the bulk which detects the fields of the bulk in the list `a` of letters on the
defect. If `a j = .inl (i, b)`, its component `j` for the field `i` is an extension of the function
`testMode 0 p t j` from the defect to the bulk: on the defect the normal derivative `b` of the
extension is this function, and all other normal derivatives are zero. -/
def probe (s : ℕ) :
    TestField odd (h+r) (t+s) (Probe.Tags (k+1)) (Fin (k+1)) where
  fn i j := if he : ∃ b, a j = .inl (i,b) then
    Normal.extend he.choose (testMode 0 p t j) ∘ split h t r s else 0
  smooth i j := by
    split
    · exact (Normal.extend_smooth _ (mode_smooth _ _ _)).comp (split h t r s).contDiff
    · exact contDiff_const
  compact i j := by
    split
    · exact (Normal.extend_compact _ (mode_compact _ _ _)).comp_isClosedEmbedding
        (split h t r s).toHomeomorph.isClosedEmbedding
    · exact HasCompactSupport.zero
  forms _ j := (Probe.forms h t j).map (tangent h t r s)
  params _ := Probe.tags (theory odd A r).odd a h t
  parity i j hn := by
    split at hn
    · rename_i he
      rw [Finset.card_map]
      have hp := Probe.tags_parity (theory odd A r).odd a (T := t) (H := h) j
      rw [he.choose_spec] at hp
      exact hp
    · exact (hn rfl).elim

/-- The test field of the defect whose components are those of `Probe.field` for the fields of the
defect in the list `a`. -/
def intrinsicProbe : TestField A.odd h t (Probe.Tags (k+1)) (Fin (k+1)) where
  fn i := (Probe.field (theory odd A r).odd a t p).fn (.inr i)
  smooth i := (Probe.field (theory odd A r).odd a t p).smooth (.inr i)
  compact i := (Probe.field (theory odd A r).odd a t p).compact (.inr i)
  forms i := (Probe.field (theory odd A r).odd a t p).forms (.inr i)
  params i := (Probe.field (theory odd A r).odd a t p).params (.inr i)
  parity i := (Probe.field (theory odd A r).odd a t p).parity (.inr i)

/-- The test fields `probe` and `intrinsicProbe` together are the test field `Probe.field` for the
letters `a` on the defect. -/
theorem test_probe (s : ℕ) :
    test odd A (probe odd A a p s) (intrinsicProbe odd A a p) =
      Probe.field (theory odd A r).odd a t p := by
  refine (TestField.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨?_,?_,?_⟩
  · funext b j
    rcases b with ⟨i,b⟩|i
    · simp only [Sum.elim_inl,restrict,probe,Set.mem_range_self,↓reduceIte]
      have hi : (⇑(split h t r s) ∘ ⇑(split h t r s).symm) = id := by
        funext x
        exact (split h t r s).apply_symm_apply _
      by_cases he : ∃ c, a j = .inl (i,c)
      · rw [dite_eq_left he,Function.comp_assoc,hi,Function.comp_id,
          Normal.trace_extend _ _ (mode_smooth _ _ _)]
        conv_rhs => rw [he.choose_spec]
        simp [eq_comm]
      · rw [dite_eq_right he,show (0 : Space (h+r) (t+s) → ℂ) ∘ (split h t r s).symm = 0
          from rfl,Normal.trace_zero,ite_eq_right (fun hh => he ⟨b,hh.symm⟩)]
    · rfl
  · funext b j
    cases b
    · exact pull_map _
    · rfl
  · funext b
    cases b <;> rfl

variable [Fintype σ] [Fintype J]

/-- **The integral of an interaction over the defect**, for a test field `φ` of the bulk and a test
field `ψ` of the defect. -/
def integral (φ : TestField odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
    Local odd A r →ₗ[ℂ] Grassmann σ :=
  (theory odd A r).integratedClass (test odd A φ ψ)

/-- **The integrals determine an interaction on the defect**: it is zero if its integral vanishes
for all test fields `φ` of the bulk and `ψ` of the defect. -/
theorem faithful (s : ℕ) (x : Local odd A r)
    (hx : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J]
      (φ : TestField odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J),
      integral odd A φ ψ x = 0) : x = 0 := by
  refine (theory odd A r).eq_zero_of_samples x fun i p _ => ?_
  have he := hx (probe odd A i.2 p s) (intrinsicProbe odd A i.2 p)
  rw [integral,test_probe] at he
  simp only [Probe.sample,LinearMap.smul_apply,LinearMap.comp_apply,he,map_zero,smul_zero]

end HTProof.Pairing.Defect.Intrinsic
end

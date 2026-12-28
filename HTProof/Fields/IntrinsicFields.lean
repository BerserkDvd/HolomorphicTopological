module

public import HTProof.Fields.DefectSeparation

/-!
# Intrinsic HT fields and normal jets on a linear defect

Section 7, F3. The intrinsic propagator pairs only the right summand.
The left summand is the full tower of restricted bulk fields. Both
kinds of letter may occur in the same local monomial.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Operator TensorProduct
open scoped Classical
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s k : ℕ}

abbrev Label (ι κ : Type) (r : ℕ) := Jet ι r ⊕ κ

variable (odd : ι → Bool) (A : PairingData κ h t)

def theory (r : ℕ) : PairingData (Label ι κ r) h t where
  odd := Sum.elim (fun b => odd b.1) A.odd
  pair
    | .inr i, .inr j => A.pair i j
    | _, _ => 0
  parity := by
    rintro (i|i) (j|j) hne <;> first | exact (hne rfl).elim | exact A.parity i j hne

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

abbrev Coupling {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (r : ℕ) :=
  (theory odd A r).SpaceAt P (h+t)

/-- The two inputs share the Grassmann parameters. -/
def test (φ : TestField odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
    TestField (theory odd A r).odd h t σ J where
  fn := Sum.elim (restrict odd h t r s φ).fn ψ.fn
  smooth := by rintro (i|i); exact (restrict odd h t r s φ).smooth i; exact ψ.smooth i
  compact := by rintro (i|i); exact (restrict odd h t r s φ).compact i; exact ψ.compact i
  forms := Sum.elim (restrict odd h t r s φ).forms ψ.forms
  params := Sum.elim (restrict odd h t r s φ).params ψ.params
  parity := by rintro (i|i); exact (restrict odd h t r s φ).parity i; exact ψ.parity i

variable (a : Fin (k+1) → Label ι κ r) (p : Fin (k+1) × Fin h → ℂ)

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

def intrinsicProbe : TestField A.odd h t (Probe.Tags (k+1)) (Fin (k+1)) where
  fn i := (Probe.field (theory odd A r).odd a t p).fn (.inr i)
  smooth i := (Probe.field (theory odd A r).odd a t p).smooth (.inr i)
  compact i := (Probe.field (theory odd A r).odd a t p).compact (.inr i)
  forms i := (Probe.field (theory odd A r).odd a t p).forms (.inr i)
  params i := (Probe.field (theory odd A r).odd a t p).params (.inr i)
  parity i := (Probe.field (theory odd A r).odd a t p).parity (.inr i)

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

def integral (φ : TestField odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J) :
    Local odd A r →ₗ[ℂ] Grassmann σ :=
  (theory odd A r).integratedClass (test odd A φ ψ)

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

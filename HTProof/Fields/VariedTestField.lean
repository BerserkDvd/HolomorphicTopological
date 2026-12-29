module

public import HTProof.Fields.DefectRestriction
public import HTProof.Fields.WedgeWords
public import HTProof.Universal.ParametrixJetDifferential

/-!
# The variation of a test field along its differential

Layer F, for statement D8 of `SPEC.md`, section 7, in particular for D1. Let `φ` be a test field and
`θ` a new odd parameter. The test field `φ.vary e` is `φ + θ dφ`. Its parameters are those of `φ`
and `θ`, which is the first one. Its components are those of `φ` and, for each of them, the
derivatives in all directions. The directions are labelled by a type `K` through the embedding `e`.
So a test field of the bulk and one of the defect can have the same set of components. A label which
is not in the image of `e` gives zero.

`firstCoeff` is the coefficient of `θ`, written on the left.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct
open scoped Classical

namespace TestField

variable {ι σ J K : Type} [LinearOrder σ] {odd : ι → Bool} {H T : ℕ}

/-- The original parameters among those with the additional odd parameter. -/
def oldParam (σ : Type) : σ ↪ Unit ⊕ₗ σ := ⟨fun s => Sum.inrₗ s, fun _ _ h => Sum.inr.inj h⟩

/-- The sign in `θ dx_c dx^S = ± dx^(c ∪ S) θ`, for `c` not in `S`. -/
def insertSign (c : Directions H T) (S : Finset (Directions H T)) : ℂ :=
  (-1 : ℂ)^(S.card+1) * (-1 : ℂ)^(S.filter (· < c)).card

/-- The derivatives of a function with compact support have compact support. -/
theorem sourceFrame_compact (c : Directions H T) {f : Space H T → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport ((sourceFrame H T).deriv c f) :=
  (hf.fderiv_apply ℝ _).add ((hf.fderiv_apply ℝ _).mul_left (f := fun _ => Complex.I))

/-- The test field `φ + θ dφ`. -/
def vary (e : Directions H T ↪ K) (φ : TestField odd H T σ J) :
    TestField odd H T (Unit ⊕ₗ σ) (J ⊕ J × K) where
  fn i := Sum.elim (φ.fn i) fun q => if h : ∃ c, e c = q.2 ∧ c ∉ φ.forms i q.1 then
    fun x => insertSign h.choose (φ.forms i q.1) *
      (sourceFrame H T).deriv h.choose (φ.fn i q.1) x else 0
  forms i := Sum.elim (φ.forms i) fun q => if h : ∃ c, e c = q.2 ∧ c ∉ φ.forms i q.1 then
    insert h.choose (φ.forms i q.1) else ∅
  params i := Sum.elim (fun j => (φ.params i j).map (oldParam σ)) fun q =>
    insert (Sum.inlₗ ()) ((φ.params i q.1).map (oldParam σ))
  smooth i := by
    rintro (j | q)
    · exact φ.smooth i j
    · simp only [Sum.elim_inr]
      split_ifs with h
      · exact contDiff_const.mul (Form.frameDeriv_smooth _ _ (φ.smooth i q.1))
      · exact contDiff_const
  compact i := by
    rintro (j | q)
    · exact φ.compact i j
    · simp only [Sum.elim_inr]
      split_ifs with h
      · exact (sourceFrame_compact _ (φ.compact i q.1)).mul_left
      · exact HasCompactSupport.zero
  parity i := by
    rintro (j | q) hn
    · simp only [Sum.elim_inl, Finset.card_map]
      exact φ.parity i j hn
    · simp only [Sum.elim_inr] at hn ⊢
      split_ifs at hn with h
      · have h1 : φ.fn i q.1 ≠ 0 := fun h0 => hn (funext fun x => by
          simp [h0, Frame.deriv, show (0 : Space H T → ℂ) = fun _ => 0 from rfl])
        have h2 : Sum.inlₗ () ∉ (φ.params i q.1).map (oldParam σ) := fun hm => by
          obtain ⟨s, -, hs⟩ := Finset.mem_map.mp hm
          exact Sum.inr_ne_inl hs
        rw [dite_eq_left h, Finset.card_insert_of_notMem h.choose_spec.2,
          Finset.card_insert_of_notMem h2, Finset.card_map, ← φ.parity i q.1 h1]
        ring
      · exact absurd rfl hn

end TestField

/-- The coefficient of the first odd parameter, written on the left. -/
def firstCoeff (σ : Type) [LinearOrder σ] [Fintype σ] :
    Grassmann (Unit ⊕ₗ σ) →ₗ[ℂ] Grassmann σ :=
  (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (TestField.oldParam σ))).toLinearMap ∘ₗ
    Grassmann.contract (Sum.inlₗ ())

/-- The coefficient of the first odd parameter in a value of the action. -/
abbrev firstPart (σ R : Type) [LinearOrder σ] [Fintype σ] [Ring R] [Algebra ℂ R] :
    Response (Unit ⊕ₗ σ) R →ₗ[ℂ] Response σ R := (firstCoeff σ).rTensor R

namespace Defect.Intrinsic

variable {ι κ σ J : Type} [LinearOrder σ] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s)}
  {A : PairingData κ h t}

/-- The variation of a test field of the bulk. -/
abbrev varyBulk (φ : TestField G.odd (h+r) (t+s) σ J) :
    TestField G.odd (h+r) (t+s) (Unit ⊕ₗ σ) (J ⊕ J × Directions (h+r) (t+s)) :=
  φ.vary (Function.Embedding.refl _)

/-- The variation of a test field of the defect, with the same set of components. -/
abbrev varyLine (r s : ℕ) (ψ : TestField A.odd h t σ J) :
    TestField A.odd h t (Unit ⊕ₗ σ) (J ⊕ J × Directions (h+r) (t+s)) :=
  ψ.vary (tangent h t r s)

end Defect.Intrinsic
end HTProof.Pairing
end

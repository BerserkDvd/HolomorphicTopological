module

public import HTProof.Universal.Wall.LetterFunctions
public import HTProof.Universal.DefectLetters
public import HTProof.Universal.DefectPolynomial

/-!
# The functions of the letters for a smooth function with compact support

Layer U, for statement D13 of `SPEC.md`. A polynomial `P` in the holomorphic derivatives acts on
functions `E` of one position (`applyJet`). If `E` is smooth with compact support, then so is
`P(∂) E`, and all its derivatives are bounded (`applyJet_smooth`, `applyJet_compact`,
`applyJet_bounded`).

For the wall, where the last real coordinate is zero, `wallPoint` is the inclusion. All holomorphic
derivatives are along the wall. So the restriction of `P(∂) E` to the wall is `P(∂)` applied to the
restriction of `E` (`applyJet_wall`). The function `jump L` of the height is zero on the wall. So
there a letter gives the restriction of `P(∂) E`, also if `e` jumps (`letterWeight_wall`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Graph.Defect (letterWord letter_smooth)
open scoped Classical

variable {H T : ℕ}

section Smooth

/-- The polynomial in terms of the words of derivatives of its monomials. -/
theorem applyJet_eq (P : MvPolynomial (Fin H) ℂ) (E : Space H T → ℂ) (x : Space H T) :
    applyJet P E x = ∑ p ∈ P.support, P.coeff p * letterWord (Normal.indices p) E x := by
  have h1 : (fun (f : Space H T → ℂ) a => spaceDeriv a f) =
      fun f a => (Graph.Defect.holFrame H T).deriv a f := by
    funext f a x
    simp only [spaceDeriv, Frame.deriv, Graph.Defect.holFrame, map_smul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  simp only [applyJet, h1, letterWord, Normal.indices, Finsupp.equivFunOnFinite_symm_coe]

theorem letterWord_compact {E : Space H T → ℂ} (hE : HasCompactSupport E) (l : List (Fin H)) :
    HasCompactSupport (letterWord l E) := by
  induction l generalizing E with
  | nil => exact hE
  | cons a l ih =>
    exact ih ((hE.fderiv_apply ℝ _).add ((hE.fderiv_apply ℝ _).mul_left (f := fun _ => Complex.I)))

theorem letterWord_zero (l : List (Fin H)) : letterWord l (0 : Space H T → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact (congrArg (letterWord l) (funext fun x => Frame.deriv_const _ _ 0 x)).trans ih

variable {E : Space H T → ℂ} (P : MvPolynomial (Fin H) ℂ)

theorem applyJet_zero : applyJet P (0 : Space H T → ℂ) = 0 := by
  funext x
  simp only [applyJet_eq, letterWord_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem applyJet_smooth (hE : ContDiff ℝ (⊤ : ℕ∞) E) : ContDiff ℝ (⊤ : ℕ∞) (applyJet P E) := by
  rw [show applyJet P E = _ from funext (applyJet_eq P E)]
  exact ContDiff.sum fun p _ => contDiff_const.mul (letter_smooth hE _)

theorem applyJet_compact (hE : HasCompactSupport E) : HasCompactSupport (applyJet P E) := by
  have h1 : HasCompactSupport (∑ p ∈ P.support, fun x =>
      P.coeff p * letterWord (Normal.indices p) E x) :=
    Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun p _ =>
        (letterWord_compact hE _).mul_left (f := fun _ => P.coeff p)
  rwa [show applyJet P E = _ from funext fun x => (applyJet_eq P E x).trans
    (Finset.sum_apply x P.support fun p x =>
      P.coeff p * letterWord (Normal.indices p) E x).symm]

theorem applyJet_bounded (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hE' : HasCompactSupport E) :
    BoundedDerivs (applyJet P E) := by
  refine ⟨applyJet_smooth P hE, fun r => ?_⟩
  obtain ⟨C, _, hC⟩ := (applyJet_compact P hE').exists_bound_iteratedFDeriv (applyJet_smooth P hE) r
  exact ⟨C, hC r le_rfl⟩

end Smooth

/-! ### On the wall -/

namespace Pairing.Defect.Intrinsic.Wall

/-- The point of the wall. -/
def wallPoint {h t : ℕ} (x : Space h t) : Space (h+0) (t+1) := (Fin.append x.1 0, Fin.append x.2 0)

end Pairing.Defect.Intrinsic.Wall

open Pairing.Defect.Intrinsic.Wall (wallPoint)

section Wall

variable {h t : ℕ}

/-- The inclusion of the wall as a linear map. -/
def wallInclusion (h t : ℕ) : Space h t →L[ℝ] Space (h+0) (t+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := wallPoint
      map_add' := fun x y => Prod.ext
        (funext (Fin.addCases (fun i => by simp only [wallPoint, Prod.fst_add, Pi.add_apply,
          Fin.append_left]) fun i => i.elim0))
        (funext (Fin.addCases (fun i => by simp only [wallPoint, Prod.snd_add, Pi.add_apply,
          Fin.append_left]) fun i => by simp [wallPoint]))
      map_smul' := fun c x => Prod.ext
        (funext (Fin.addCases (fun i => by simp only [wallPoint, Prod.smul_fst, Pi.smul_apply,
          Fin.append_left, RingHom.id_apply]) fun i => i.elim0))
        (funext (Fin.addCases (fun i => by simp only [wallPoint, Prod.smul_snd, Pi.smul_apply,
          Fin.append_left, RingHom.id_apply]) fun i => by simp [wallPoint])) }

theorem wallInclusion_single (a : Fin h) (c : ℂ) :
    wallInclusion h t (Pi.single a c, 0) = (Pi.single (M := fun _ : Fin (h+0) => ℂ) a c, 0) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact Fin.append_left (n := 0) (Pi.single a c) 0 i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

/-- The function `jump L` of the height is zero on the wall. -/
theorem jump_wall (L : ℝ) (x : Space h t) : jump L (height (wallPoint x)) = 0 := by
  rw [show height (wallPoint x) = 0 from Fin.append_right (n := 1) x.2 0 0]
  simp [jump, halfErf]

variable {E : Space (h+0) (t+1) → ℂ}

theorem wall_smooth (hE : ContDiff ℝ (⊤ : ℕ∞) E) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Space h t => E (wallPoint x) :=
  hE.comp (wallInclusion h t).contDiff

theorem wall_compact (hE : HasCompactSupport E) :
    HasCompactSupport fun x : Space h t => E (wallPoint x) := by
  let p (y : Space (h+0) (t+1)) : Space h t := (y.1, fun i => y.2 i.castSucc)
  refine HasCompactSupport.of_support_subset_isCompact ((hE : IsCompact (tsupport E)).image
    (f := p) (by fun_prop)) fun x hx => ⟨wallPoint x, subset_tsupport _ hx, ?_⟩
  exact Prod.ext (funext fun i => Fin.append_left (n := 0) x.1 0 i)
    (funext fun i => Fin.append_left (n := 1) x.2 0 i)

/-- **The restriction to the wall** commutes with the holomorphic derivatives. -/
theorem applyJet_wall (hE : ContDiff ℝ (⊤ : ℕ∞) E) (P : MvPolynomial (Fin h) ℂ) (x : Space h t) :
    applyJet P (fun x : Space h t => E (wallPoint x)) x =
      applyJet (H := h+0) P E (wallPoint x) := by
  have h1 (l : List (Fin h)) : letterWord l (fun x : Space h t => E (wallPoint x)) x =
      letterWord (H := h+0) l E (wallPoint x) := by
    induction l generalizing E with
    | nil => rfl
    | cons a l ih =>
      refine Eq.trans (congrArg (fun f => letterWord l f x) (funext fun y => ?_))
        (ih (letter_smooth hE [a]))
      have h1 (v : Space h t) : fderiv ℝ (fun x : Space h t => E (wallPoint x)) y v =
          fderiv ℝ E (wallPoint y) (wallInclusion h t v) := by
        have h2 := fderiv_comp y (hE.differentiable (by simp) (wallInclusion h t y))
          (wallInclusion h t).differentiableAt
        rw [(wallInclusion h t).fderiv] at h2
        exact congrArg (· v) h2
      simp only [Frame.deriv, Graph.Defect.holFrame, h1, map_smul, wallInclusion_single]
  rw [applyJet_eq, applyJet_eq]
  exact Finset.sum_congr rfl fun p _ => congrArg _ (h1 _)

/-- **On the wall a letter has no jump.** -/
theorem letterWeight_wall (hE : ContDiff ℝ (⊤ : ℕ∞) E) (L : ℝ) (j : ℂ)
    (P : MvPolynomial (Fin h) ℂ) (x : Space h t) : letterWeight (h := h) L j E P (wallPoint x) =
      applyJet P (fun x : Space h t => E (wallPoint x)) x := by
  rw [letterWeight, jump_wall, Complex.ofReal_zero, mul_zero, add_zero]
  exact (applyJet_wall hE P x).symm

end Wall

end HTProof
end

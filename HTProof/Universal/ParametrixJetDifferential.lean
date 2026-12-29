module

public import HTProof.Analysis.SecondDeriv
public import HTProof.Universal.EdgeForms

/-!
# Holomorphic derivatives commute with the differential

Layer U, for statement D8 of `SPEC.md`, section 7. Let the coefficients of a form be smooth. The
derivative of all coefficients along a constant direction commutes with the differential, also if
the two belong to different frames (`Form.mapCoeff_deriv_dOn_comm`). So the holomorphic derivatives
along a word commute with the differential of forms on the relative position of an edge
(`holJetForm_dOn_comm`).
-/

@[expose] public section
noncomputable section
namespace HTProof
open Grassmann
open scoped Classical

namespace Form

variable {E J A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] [Fintype J]

/-- The coefficient `K` of the differential of a form is a sum over the directions `j` and the sets
`I`: the derivative in the direction `j` of the coefficient `I` of the form, times the coefficient
`K` of the product of `θ j` and the monomial `I`. -/
theorem coeff_dOn_sum (F : Frame E J) (s : Finset J) (ω : Form E J) (K : Finset J) :
    coeff K (dOn F s ω) = fun x => ∑ j ∈ s, ∑ I,
      Grassmann.coeff K (θ j * monomial I) * F.deriv j (coeff I ω) x := by
  funext x
  simp only [coeff,dOn,mapCoeff,ofCoeff,map_sum,Finset.mul_sum,mul_smul_comm,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
  ring

/-- The derivative of a smooth function along a direction of a frame is smooth. -/
theorem frameDeriv_smooth (F : Frame E A) (a : A) {f : E → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (F.deriv a f) :=
  ((hf.fderiv_right (by simp)).clm_apply contDiff_const).add
    (contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const))

/-- The differential commutes with the derivative of all coefficients along a direction of a second
frame. -/
theorem mapCoeff_deriv_dOn_comm (F : Frame E J) (F' : Frame E A) (a : A)
    (s : Finset J) (ω : Form E J)
    (hs : ∀ I, ContDiff ℝ (⊤ : ℕ∞) (coeff I ω)) :
    dOn F s (mapCoeff (F'.deriv a) ω) = mapCoeff (F'.deriv a) (dOn F s ω) := by
  funext x
  refine Grassmann.monomial.ext_elem fun K => ?_
  change coeff K (dOn F s (mapCoeff (F'.deriv a) ω)) x =
    coeff K (mapCoeff (F'.deriv a) (dOn F s ω)) x
  have hc (I : Finset J) : coeff I (mapCoeff (F'.deriv a) ω) = F'.deriv a (coeff I ω) := by
    rw [mapCoeff,coeff_ofCoeff]
  have hc' : coeff K (mapCoeff (F'.deriv a) (dOn F s ω)) =
      F'.deriv a (coeff K (dOn F s ω)) := by rw [mapCoeff,coeff_ofCoeff]
  rw [hc',coeff_dOn_sum,coeff_dOn_sum]
  simp only [hc]
  let c (j : J) (I : Finset J) := Grassmann.coeff K (θ j * monomial I)
  let f (j : J) (I : Finset J) := fun x => F.deriv j (coeff I ω) x * c j I
  have hf (j : J) (I : Finset J) : ContDiff ℝ (⊤ : ℕ∞) (f j I) :=
    (frameDeriv_smooth F j (hs I)).mul contDiff_const
  have hfun : (fun x => ∑ j ∈ s, ∑ I, c j I * F.deriv j (coeff I ω) x) =
      fun x => ∑ j ∈ s, ∑ I, f j I x := by
    funext x
    simp only [f,mul_comm]
  change (∑ j ∈ s, ∑ I, c j I * F.deriv j (F'.deriv a (coeff I ω)) x) =
    F'.deriv a (fun x => ∑ j ∈ s, ∑ I, c j I * F.deriv j (coeff I ω) x) x
  rw [hfun,Frame.deriv_sum _ _ s _ (fun j _ =>
    (ContDiff.sum fun I _ => hf j I).differentiable (by simp) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Frame.deriv_sum _ _ Finset.univ _ (fun I _ => (hf j I).differentiable (by simp) x)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [show f j I = (fun x => F.deriv j (coeff I ω) x * c j I) from rfl,
    Frame.deriv_mul_const F' a ((frameDeriv_smooth F j (hs I)).differentiable (by simp) x),
    Frame.deriv_deriv_comm F F' j a ((hs I).of_le (by simp)).contDiffAt,mul_comm]

end Form

variable {H T : ℕ}

/-- **The holomorphic derivatives along a word commute with the differential** of forms with smooth
coefficients. -/
theorem holJetForm_dOn_comm (q : List (Fin H)) (F : Frame (Space H T) (Dir H T))
    (s : Finset (Dir H T)) (ω : Form (Space H T) (Dir H T))
    (hs : ∀ I, ContDiff ℝ (⊤ : ℕ∞) (Form.coeff I ω)) :
    Form.dOn F s (holJetForm q ω) = holJetForm q (Form.dOn F s ω) := by
  have hcons (a : Fin H) (l : List (Fin H)) (η : Form (Space H T) (Dir H T)) :
      holJetForm (a::l) η = Form.mapCoeff (holDir a) (holJetForm l η) := by
    funext x
    refine Grassmann.monomial.ext_elem fun I => ?_
    change Form.coeff I (holJetForm (a::l) η) x =
      Form.coeff I (Form.mapCoeff (holDir a) (holJetForm l η)) x
    rw [holJetForm_coeff,Form.mapCoeff,Form.coeff_ofCoeff,holJetForm_coeff]
    rfl
  induction q with
  | nil =>
    simp only [holJetForm,holWord,List.foldr_nil,Form.mapCoeff,Form.ofCoeff_coeff]
  | cons a q ih =>
    rw [hcons,hcons]
    change Form.dOn F s (Form.mapCoeff ((gaugeFrame H T).deriv (Sum.inl a)) (holJetForm q ω)) =
      Form.mapCoeff ((gaugeFrame H T).deriv (Sum.inl a)) (holJetForm q (Form.dOn F s ω))
    rw [Form.mapCoeff_deriv_dOn_comm F (gaugeFrame H T) (Sum.inl a) s _ (fun I => by
      rw [holJetForm_coeff]
      exact holWord_smooth q (hs I)),ih]

end HTProof
end

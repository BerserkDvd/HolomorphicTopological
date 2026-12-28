module

public import HTProof.Universal.DefectVertex

/-!
# Differentiating a translation average

Section 7, U8(d). Take any word in constant holomorphic directions
in the base of a controlled integral. The corresponding word in the
integrand has zero fibre component. This also compares two different
integral representations of the same function.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory FibreEnvelope
open scoped Classical
variable {E X Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def differentiate (v : ι → ℂ → E) (l : List ι) (f : E → ℂ) :=
  l.foldl (fun u i => holo (v i) u) f

def horizontal (X : Type) [Zero X] (v : ι → ℂ → E) (i : ι) (c : ℂ) : E × X := (v i c,0)

theorem differentiate_test {g : E → ℝ} {f : E → ℂ} (hf : Enveloped g f)
    (v : ι → ℂ → E) (l : List ι) : Enveloped g (differentiate v l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (holo_test (v i) hf)

theorem differentiate_comp {g : E → ℝ} {f : E → ℂ} (hf : Enveloped g f)
    (L : X →L[ℝ] E) (v : ι → ℂ → X) (w : ι → ℂ → E) (l : List ι)
    (he : ∀ i ∈ l, ∀ c, L (v i c) = w i c) :
    differentiate v l (f ∘ L) = differentiate w l f ∘ L := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have hd : holo (v i) (f ∘ L) = holo (w i) f ∘ L := by
      funext x
      have hh := ((hf.differentiable (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
      simp only [holo,hh,ContinuousLinearMap.comp_apply,he i (List.mem_cons_self ..),
        Function.comp_apply]
    change differentiate v l (holo (v i) (f ∘ L)) = differentiate w l (holo (w i) f) ∘ L
    rw [hd]
    exact ih (holo_test (w i) hf) fun j hj => he j (List.mem_cons_of_mem _ hj)

variable [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {g : E × X → ℝ} {F : E × X → ℂ} (hg : FibreEnvelope μ g) (hf : Enveloped g F)

include hg hf

theorem holo_marginal (v : ℂ → E) :
    holo v (marginal μ F) = marginal μ (holo (fun c => (v c,0)) F) := by
  funext x
  have hi (c) := hg.integrable (hf.fderiv_apply (v c,0)) x
  simp only [holo,(hg.derivative hf x).2,marginal]
  rw [integral_div,integral_add (hi 1) ((hi (-Complex.I)).const_mul _),integral_const_mul]

theorem word_marginal (v : ι → ℂ → E) (l : List ι) :
    differentiate v l (marginal μ F) = marginal μ (differentiate (horizontal X v) l F) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    change differentiate v l (holo (v i) (marginal μ F)) =
      marginal μ (differentiate (horizontal X v) l (holo (horizontal X v i) F))
    rw [holo_marginal hg hf]
    exact ih (holo_test (horizontal X v i) hf)

variable [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} {q : E × Y → ℝ} {H : E × Y → ℂ}

theorem compare_marginals (hq : FibreEnvelope ν q) (hh : Enveloped q H)
    (he : marginal μ F = marginal ν H) (v : ι → ℂ → E) (l : List ι) (x : E) :
    (∫ y, differentiate (horizontal X v) l F (x,y) ∂μ) =
      ∫ y, differentiate (horizontal Y v) l H (x,y) ∂ν := by
  have h := congrArg (differentiate v l) he
  rw [word_marginal hg hf,word_marginal hq hh] at h
  exact congrFun h x

end HTProof.Graph.Defect
end

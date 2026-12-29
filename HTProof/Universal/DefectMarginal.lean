module

public import HTProof.Analysis.FibreEnvelope
public import HTProof.Universal.DefectSlices

/-!
# Holomorphic derivatives of an integral with parameters

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). No graph appears in this file.
Let `F` be a smooth function on `E × X`, and let all its derivatives be bounded by multiples of a
function which is integrable along the fibres `X` (`FibreEnvelope`). Its integral over `X` is the
function `marginal μ F` on `E`. The iterated holomorphic derivatives of this function are the
integrals over `X` of the derivatives of `F` in the same directions of `E` (`word_marginal`). So if
two functions on `E × X` and `E × Y` have the same integral over the fibres, the integrals of their
derivatives are equal as well (`compare_marginals`).

This is applied to integrals over common translations of the vertices of a graph
(`DefectTransfer.lean`, `DefectSpecimen.lean`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open MeasureTheory FibreEnvelope
open scoped Classical
variable {E X Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The iterated holomorphic derivative of `f` along the word `l`. The vector of the direction `i`
for the complex number `c` is `v i c`. -/
def differentiate (v : ι → ℂ → E) (l : List ι) (f : E → ℂ) :=
  l.foldl (fun u i => holo (v i) u) f

/-- The directions `v` in `E` as directions in `E × X` without a component in `X`. -/
def horizontal (X : Type) [Zero X] (v : ι → ℂ → E) (i : ι) (c : ℂ) : E × X := (v i c,0)

/-- If all derivatives of `f` are bounded by multiples of `g`, so are those of
`differentiate v l f`. -/
theorem differentiate_test {g : E → ℝ} {f : E → ℂ} (hf : Enveloped g f)
    (v : ι → ℂ → E) (l : List ι) : Enveloped g (differentiate v l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (holo_test (v i) hf)

/-- The chain rule for a linear map `L` which maps the directions `v` to the directions `w`. -/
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

/-- A holomorphic derivative of the integral is the integral of the derivative. -/
theorem holo_marginal (v : ℂ → E) :
    holo v (marginal μ F) = marginal μ (holo (fun c => (v c,0)) F) := by
  funext x
  have hi (c) := hg.integrable (hf.fderiv_apply (v c,0)) x
  simp only [holo,(hg.derivative hf x).2,marginal]
  rw [integral_div,integral_add (hi 1) ((hi (-Complex.I)).const_mul _),integral_const_mul]

/-- **An iterated holomorphic derivative of the integral** is the integral of the iterated
derivative. -/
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

/-- If two functions have the same integral over their fibres, so have their derivatives in the
directions of `E`. -/
theorem compare_marginals (hq : FibreEnvelope ν q) (hh : Enveloped q H)
    (he : marginal μ F = marginal ν H) (v : ι → ℂ → E) (l : List ι) (x : E) :
    (∫ y, differentiate (horizontal X v) l F (x,y) ∂μ) =
      ∫ y, differentiate (horizontal Y v) l H (x,y) ∂ν := by
  have h := congrArg (differentiate v l) he
  rw [word_marginal hg hf,word_marginal hq hh] at h
  exact congrFun h x

end HTProof.Graph.Defect
end

module

public import HTProof.Analysis.EnvelopedProduct
public import HTProof.Universal.SingleVertex

/-!
# A bound for the integrand of an amplitude

Layer U, for statement U8 of `SPEC.md`, section 3. The function `Graph.heatMajorant` is a product of
powers of the times with exponents larger than `-1`. For test forms which decay along auxiliary
edges the integrals over the positions are bounded by multiples of it (`Graph.Decay.bound` in
`HeatDecay.lean`). The file also defines the product `Graph.weightTest` of a test form and a
function. The product of test data and a function with bounded derivatives is again test data
(`Graph.test_weight`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Graph

open MeasureTheory Filter Topology
open scoped Classical

variable {s a H T : ℕ}



variable {A : TestForm s H T} (hA : IsTestData A)

/-- The product of the test form `A` and the function `f` of the positions. -/
def weightTest (A : TestForm s H T) (f : (Fin s → Space H T) → ℂ) : TestForm s H T :=
  fun x => f x • A x

include hA in
/-- The product of test data and a function with bounded derivatives is test data. -/
theorem test_weight {f : (Fin s → Space H T) → ℂ} (hf : Enveloped (fun _ => 1) f) :
    IsTestData (weightTest A f) := by
  have h (I) : Enveloped (fun _ => 1) (Form.coeff I (weightTest A f)) := by
    have h' : Enveloped (fun _ => 1) (Form.coeff I A) :=
      ⟨hA.1 I,by simpa only [mul_one] using hA.2.1 I⟩
    have he : Form.coeff I (weightTest A f) = fun x => f x * Form.coeff I A x := by
      funext x
      simp only [Form.coeff,weightTest,map_smul,smul_eq_mul]
    rw [he]
    simpa only [one_mul] using hf.mul h'
  refine ⟨fun I => (h I).1,fun I => by simpa only [mul_one] using (h I).2,?_⟩
  obtain ⟨v,K,hK,hv⟩ := hA.2.2
  exact ⟨v,K,hK,fun x hx => by rw [weightTest,hv x hx,smul_zero]⟩

/-- The function `∏ t_i^(-1 + 1/(2a))` of `a` times, a bound for the integrals over the
positions. -/
def heatMajorant (t : Fin a → ℝ) := ∏ i, t i ^ (-1 + 1 / (2 * (a : ℝ)))

end HTProof.Graph

end

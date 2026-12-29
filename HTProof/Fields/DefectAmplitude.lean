module

public import HTProof.Fields.DefectSigned

/-!
# The sum over the matchings as a linear function of the derivatives of the letters

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). Let letters `a i` be given at the
vertices `w i`. The sum over their matchings of the graph integrals is a linear function `amplitude`
of a polynomial in the derivatives of the letters. The scale is a real number for the integrals over
the times, or of the type `Graph.Defect.Upper` for the upper faces.

In the term in which the vertices in a set `B` come together one can fix the matching `x` of the
letters in `B`, and sum over the matchings of the letters which are left over. The result
`remaining` is the amplitude of these letters. It is evaluated on one polynomial, the output of the
first step (`survivingInput`), which does not depend on the second matching (`surviving_block`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {l : ℕ} (G : PairingData ι (h+r) (t+s)) (φ : TestField G.odd (h+r) (t+s) σ J)
  (ℏ : R) (radius : Λ) (L : Λ) (D : Finset (Fin (n+1))) (b : R)
  {w : Fin l → Fin (n+1)} (a : Fin l → ι)

/-- The integral of the graph of the matching `p`, as a linear function of a polynomial in the
derivatives of the letters `a i`. It contains the pairings with the Koszul sign, the power of the
loop parameter and the coefficient `b`. It is zero if the graph is not connected or no letter is
left over. -/
def matchingAmplitude (p : Matching w) : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  if (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      (TensorProduct.mk ℂ (Grassmann σ) R |>.flip
        (ℏ ^ loops (n+1) p.val.card * b)).comp
        ((exteriorValue φ (a ∘ freeLabel p) (freeOwner p) D (graph p) radius).comp
          (arrange p).toLinearMap)
  else 0

/-- The definition of `matchingAmplitude`, evaluated on a polynomial `U`. -/
theorem matchingAmplitude_eq (p : Matching w) (U : Jets (Fin l) (h+r)) :
    matchingAmplitude G φ ℏ radius D b a p U =
      if (graph p).Connected ∧ 0 < (unused p).card then
        wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
          (exteriorValue φ (a ∘ freeLabel p) (freeOwner p) D (graph p) radius (arrange p U) ⊗ₜ[ℂ]
            (ℏ ^ loops (n+1) p.val.card * b)) else 0 := by
  rw [matchingAmplitude]
  split <;> rfl

/-- **The amplitude** of the letters `a i` at the vertices `w i`: the sum over their matchings of
the integrals of the graphs, as a linear function of a polynomial in the derivatives of the letters.
Here `D` is the set of the vertices on the defect, and `b` is a coefficient. -/
def amplitude (w : Fin l → Fin (n+1)) (a : Fin l → ι) : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  ∑ p : Matching w, matchingAmplitude G φ ℏ radius D b a p

/-- If there is no letter at the last vertex and there is another vertex, the amplitude is zero,
because no graph is connected. -/
theorem amplitude_empty (hn : 0 < n) (hw : ¬ ∃ i, w i = Fin.last n)
    (P : Jets (Fin l) (h+r)) : amplitude G φ ℏ radius D b w a P = 0 := by
  rw [amplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matchingAmplitude_eq,ite_eq_right (fun hp => hw (last_occurs p hn hp.1))]

variable (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (hc : 0 < r+s) {B : Finset (Fin (n+1))}

/-- The output of the matching `x` of letters at the vertices in `B`: the contraction for `x`, with
its pairings and the sign `faceSign` of the induced graph on `B`. It is a polynomial in the
derivatives of the letters which are left over. -/
def survivingInput (x : Inside w B) (P : Jets (Fin l) (h+r)) :=
  faceSign (innerMarks D B) h t r s •
    (insideFactor B x (oddPlaces G.odd a) (G.fields.coeff a) • first D B x t hc P)

/-- The sum over the matchings of the letters which are left over by `x`: their amplitude for the
graphs with `B` contracted, evaluated on the output of `x`. The coefficient contains the power of
the loop parameter for `x` and the coefficients of all vertices, with the signs `volumeSign` and
`exteriorCrossing`. -/
def remaining (x : Inside w B) (P : Jets (Fin l) (h+r)) : Response σ R :=
  volumeSign (outerMarks D B) h t r s •
    (exteriorCrossing B u (rootDegree D B h t r s) •
      amplitude G φ ℏ L (outerMarks D B)
        (collect (count (oddPlaces G.odd a) w) u c Bᶜ *
          (ℏ ^ loops B.card x.val.val.card * collect (count (oddPlaces G.odd a) w) u c B))
        (collapse B ∘ freeOwner x.val) (a ∘ freeLabel x.val) (survivingInput G D a hc x P))

/-- For a fixed matching `x` of letters at the vertices in `B` the sum over the second matchings is
`remaining`. -/
theorem surviving_sum (x : Inside w B) (P : Jets (Fin l) (h+r)) :
    (∑ y : Next B x.val, if (graph y).Connected ∧ 0 < (unused y).card then
      survivingTerm D B hc φ a (oddPlaces G.odd a) (G.fields.coeff a) u c ℏ P L x y else 0) =
      remaining G φ ℏ L D a u c hc x P := by
  simp only [remaining,survivingInput,map_smul,amplitude,LinearMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [survivingTerm,matchingAmplitude_eq]
  split
  · rw [G.fields.free_pair]
    have he : oddPlaces G.odd (a ∘ freeLabel x.val) = freeOdd x.val (oddPlaces G.odd a) :=
      G.fields.free_odd a x.val
    rw [he]
    simp only [smul_smul]
    congr 1
    ring
  · simp

/-- **The term of the set `B` is a sum over the first matchings** alone. The summand is the sum
`remaining` over the matchings of the letters which are left over. -/
theorem surviving_block (B : Finset (Fin (n+1))) (P : Jets (Fin l) (h+r)) :
    survivingBlock (w := w) D B hc φ a (oddPlaces G.odd a) (G.fields.coeff a) u c ℏ P L =
      ∑ x : Inside w B, if firstActive B x then remaining G φ ℏ L D a u c hc x P else 0 := by
  simp only [survivingBlock,surviving_sum]

end HTProof.Pairing.Marked
end

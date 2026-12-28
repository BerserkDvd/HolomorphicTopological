module

public import HTProof.Fields.DefectSigned

/-!
# A single exterior amplitude for each inner matching

Section 7, D3. The output of the first matching is the jet
polynomial in a linear exterior amplitude. Vacuum inner outputs
are killed by connectedness of the quotient.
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

def matchingAmplitude (p : Matching w) : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  if (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      (TensorProduct.mk ℂ (Grassmann σ) R |>.flip
        (ℏ ^ loops (n+1) p.val.card * b)).comp
        ((exteriorValue φ (a ∘ freeLabel p) (freeOwner p) D (graph p) radius).comp
          (arrange p).toLinearMap)
  else 0

theorem matchingAmplitude_eq (p : Matching w) (U : Jets (Fin l) (h+r)) :
    matchingAmplitude G φ ℏ radius D b a p U =
      if (graph p).Connected ∧ 0 < (unused p).card then
        wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
          (exteriorValue φ (a ∘ freeLabel p) (freeOwner p) D (graph p) radius (arrange p U) ⊗ₜ[ℂ]
            (ℏ ^ loops (n+1) p.val.card * b)) else 0 := by
  rw [matchingAmplitude]
  split <;> rfl

def amplitude (w : Fin l → Fin (n+1)) (a : Fin l → ι) : Jets (Fin l) (h+r) →ₗ[ℂ] Response σ R :=
  ∑ p : Matching w, matchingAmplitude G φ ℏ radius D b a p

theorem amplitude_empty (hn : 0 < n) (hw : ¬ ∃ i, w i = Fin.last n)
    (P : Jets (Fin l) (h+r)) : amplitude G φ ℏ radius D b w a P = 0 := by
  rw [amplitude,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [matchingAmplitude_eq,ite_eq_right (fun hp => hw (last_occurs p hn hp.1))]

variable (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (hc : 0 < r+s) {B : Finset (Fin (n+1))}

def survivingInput (x : Inside w B) (P : Jets (Fin l) (h+r)) :=
  faceSign (innerMarks D B) h t r s •
    (insideFactor B x (oddPlaces G.odd a) (G.fields.coeff a) • first D B x t hc P)

def remaining (x : Inside w B) (P : Jets (Fin l) (h+r)) : Response σ R :=
  volumeSign (outerMarks D B) h t r s •
    (exteriorCrossing B u (rootDegree D B h t r s) •
      amplitude G φ ℏ L (outerMarks D B)
        (collect (count (oddPlaces G.odd a) w) u c Bᶜ *
          (ℏ ^ loops B.card x.val.val.card * collect (count (oddPlaces G.odd a) w) u c B))
        (collapse B ∘ freeOwner x.val) (a ∘ freeLabel x.val) (survivingInput G D a hc x P))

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

theorem surviving_block (B : Finset (Fin (n+1))) (P : Jets (Fin l) (h+r)) :
    survivingBlock (w := w) D B hc φ a (oddPlaces G.odd a) (G.fields.coeff a) u c ℏ P L =
      ∑ x : Inside w B, if firstActive B x then remaining G φ ℏ L D a u c hc x P else 0 := by
  simp only [survivingBlock,surviving_sum]

end HTProof.Pairing.Marked
end

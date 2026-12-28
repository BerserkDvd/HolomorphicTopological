module

public import HTProof.Fields.DefectOutput
public import HTProof.Fields.LambdaTerms

/-!
# Terms of the mixed brackets with momenta

Layer F, section 7 of `SPEC.md`, for a defect without fields of its own. The contribution of one set
of pairs of letters to a bracket of interactions in the bulk and on the defect, in which the inputs
have momenta, and its value at momentum zero.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct
open scoped Classical

variable {ι : Type} {n m h t r s : ℕ}
variable (D : Finset (Fin n)) (A : Graph n m) (hc : 0 < r+s) [Fintype ι] (ρ : ι → Fin n)
  (μ : Fin n → Lambda.Mom (h+r))

def source (i : Fin n × Fin (h+r)) : Jets ι (h+r) :=
  jetAt ρ i.1 i.2 + MvPolynomial.C (μ i.1 i.2)

def act (t : ℕ) (hc : 0 < r+s) :
    Jets (Letter m ι) (h+r) →ₗ[ℂ] Jets ι (h+r) :=
  (Marked.reduce D A (source ρ μ) t hc).comp (differences m ι _).toLinearMap

theorem act_zero : act D A ρ (0 : Fin n → Lambda.Mom (h+r)) t hc =
    Marked.insert D A (Function.Embedding.refl _) ρ t hc := by
  have he : source ρ (0 : Fin n → Lambda.Mom (h+r)) = (fun i => jetAt ρ i.1 i.2) := by
    funext i
    simp [source]
  rw [act,he,Marked.insert]
  rfl

end HTProof.Pairing.Defect.Momentum

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct
open scoped Classical

variable {ι : Type} {n h t r s l : ℕ}

open JetWord

abbrev jetOdd (odd : ι → Bool) (r : ℕ) : Jet ι r → Bool := fun i => odd i.1

def packOp (odd : ι → Bool) (h t r : ℕ) (a : Fin l → ι) (hl : 0 < l) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Op (jetOdd odd r) h :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    remove (jetOdd odd r) h
      (((Defect.labels odd h t r).fields.letters (packed a hl d).label).realize
        (tensorJets (packed a hl d).jet))

theorem pack_class (G : PairingData ι (h+r) (t+s)) (a : Fin l → ι) (hl : 0 < l)
    (P : Jets (Fin l) (h+r)) :
    (totalsOp (jetOdd G.odd r) h).mkQ (packOp G.odd h t r a hl P) =
      Marked.pack G.odd h t r a hl P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,Marked.pack_monomial G]
    congr 1
    have he : packOp G.odd h t r a hl (monomial d 1) =
        remove (jetOdd G.odd r) h
          (((Defect.labels G.odd h t r).fields.letters (packed a hl d).label).realize
            (tensorJets (packed a hl d).jet)) :=
      Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    rw [he]
    rfl

def tangent (μ : Fin n → Lambda.Mom (h+r)) : Lambda.Mom h :=
  fun a => ∑ i, μ i (Fin.castAdd r a)

end HTProof.Pairing.Defect.Momentum

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct
open scoped Classical

variable {ι : Type} {n h r : ℕ}

open JetWord

def atZero (odd : ι → Bool) (n h r : ℕ) :
    Lambda.Classes (jetOdd odd r) (tangent (h := h) (r := r)
      (0 : Fin n → Lambda.Mom (h+r))) →ₗ[ℂ] Local odd h r :=
  (Lambda.opTotals (jetOdd odd r) (tangent (h := h) (r := r)
      (0 : Fin n → Lambda.Mom (h+r)))).mapQ (totalsOp (jetOdd odd r) h) LinearMap.id (by
    rw [show tangent (h := h) (r := r) (0 : Fin n → Lambda.Mom (h+r)) = 0 by
      funext i; simp [tangent],Lambda.opTotals_zero]
    exact le_rfl)

end HTProof.Pairing.Defect.Momentum

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical

variable {ι R : Type} {n m k h t r s l : ℕ}

open Koszul JetWord

variable [Ring R] [Algebra ℂ R] (G : PairingData ι (h+r) (t+s)) (D : Finset (Fin (n+1)))
  (hc : 0 < r+s) (μ : Fin (n+1) → Lambda.Mom (h+r)) (ℏ b : R) (w : Fin l → Fin (n+1))
  (a : Fin l → ι)

def exterior (odd : ι → Bool) (D : Finset (Fin (n+1))) (hc : 0 < r+s)
    (μ : Fin (n+1) → Lambda.Mom (h+r)) (t : ℕ)
    (a : Fin k → ι) (ρ : Fin k → Fin (n+1)) (A : Graph (n+1) m) (hk : 0 < k) :=
  (Lambda.opTotals (jetOdd odd r) (tangent μ)).mkQ.comp
    ((packOp odd h t r a hk).comp (act D A ρ μ t hc))

def term {w : Fin l → Fin (n+1)} (p : Matching w) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Lambda.Classes (jetOdd G.odd r) (tangent μ) ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      (TensorProduct.mk ℂ _ R |>.flip (ℏ ^ loops (n+1) p.val.card * b)).comp
        ((exterior G.odd D hc μ t (a ∘ freeLabel p) (freeOwner p) (graph p) hp.2).comp
          (arrange p).toLinearMap)
  else 0

theorem term_eq {w : Fin l → Fin (n+1)} (p : Matching w) (P : Jets (Fin l) (h+r)) :
    term G D hc μ ℏ b a p P =
      if hp : (graph p).Connected ∧ 0 < (unused p).card then
        wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
          (exterior G.odd D hc μ t (a ∘ freeLabel p) (freeOwner p) (graph p) hp.2
            (arrange p P) ⊗ₜ[ℂ] (ℏ ^ loops (n+1) p.val.card * b)) else 0 := by
  rw [term]
  split <;> rfl

end HTProof.Pairing.Defect.Momentum

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical

variable {ι R : Type} {n h r : ℕ}

open Koszul JetWord

variable [Ring R] [Algebra ℂ R] (μ : Fin (n+1) → Lambda.Mom (h+r))

open Lambda
open Function

abbrev Target (odd : ι → Bool) (h r : ℕ) (μ : Fin (n+1) → Mom (h+r)) (R : Type)
    [Ring R] [Algebra ℂ R] := Classes (jetOdd odd r) (tangent μ) ⊗[ℂ] R

end HTProof.Pairing.Defect.Momentum

end

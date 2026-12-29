module

public import HTProof.Fields.DefectOutput
public import HTProof.Fields.LambdaTerms

/-!
# The brackets with momenta: the contribution of one matching

Layer F of `SPEC.md`, for a defect without fields of its own. The inputs of a bracket are
interactions in the bulk or on the defect with momenta: the input at the vertex `v` is the class of
an operator times the plane wave with the momentum `μ v`. Then the momentum of a vertex acts as the
sum of the derivatives of the letters at this vertex plus `μ v` (`source`). The output is an
interaction on the defect. Its momentum is the sum of the momenta of the inputs, in the directions
along the defect (`tangent`).

* `term` is the contribution of one matching of the letters. It is a linear function of a polynomial
  in the derivatives of the letters, with values in the space `Target` of the interactions with this
  momentum.
* `act_zero`: at momentum zero the contraction of the edges is `Marked.insert`, the one for
  interactions without momenta.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct
open scoped Classical

variable {ι : Type} {n m h t r s : ℕ}
variable (D : Finset (Fin n)) (A : Graph n m) (hc : 0 < r+s) [Fintype ι] (ρ : ι → Fin n)
  (μ : Fin n → Lambda.Mom (h+r))

/-- The momentum of the vertex `i.1` in the direction `i.2`: the sum of the derivatives of the
letters at this vertex, plus the momentum `μ` of the input at this vertex. -/
def source (i : Fin n × Fin (h+r)) : Jets ι (h+r) :=
  jetAt ρ i.1 i.2 + MvPolynomial.C (μ i.1 i.2)

/-- **The contraction of all edges of the graph `A`** for inputs with the momenta `μ v`: a
polynomial in the derivatives of the letters at the ends of the edges and of the free letters is
mapped to a polynomial in the derivatives of the free letters. -/
def act (t : ℕ) (hc : 0 < r+s) :
    Jets (Letter m ι) (h+r) →ₗ[ℂ] Jets ι (h+r) :=
  (Marked.reduce D A (source ρ μ) t hc).comp (differences m ι _).toLinearMap

/-- For inputs with momentum zero the contraction of the edges is the one for interactions without
momenta. -/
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

/-- The parity of the letter `(i, p)` on the defect: the one of the bulk field `φ_i`. -/
abbrev jetOdd (odd : ι → Bool) (r : ℕ) : Jet ι r → Bool := fun i => odd i.1

/-- The local operator on the defect of a polynomial in the momenta of the bulk fields `a i`,
without its constant term. No total derivatives are divided out. -/
def packOp (odd : ι → Bool) (h t r : ℕ) (a : Fin l → ι) (hl : 0 < l) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Op (jetOdd odd r) h :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    remove (jetOdd odd r) h
      (((Defect.labels odd h t r).fields.letters (packed a hl d).label).realize
        (tensorJets (packed a hl d).jet))

/-- The class of the operator `packOp` of a polynomial, modulo total derivatives along the defect,
is the interaction `Marked.pack` of the polynomial. -/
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

/-- **The momentum of the output**: the sum of the momenta of the inputs, in the directions along
the defect. -/
def tangent (μ : Fin n → Lambda.Mom (h+r)) : Lambda.Mom h :=
  fun a => ∑ i, μ i (Fin.castAdd r a)

end HTProof.Pairing.Defect.Momentum

namespace HTProof.Pairing.Defect.Momentum

open MvPolynomial Graph Graph.Defect Operator TensorProduct
open scoped Classical

variable {ι : Type} {n h r : ℕ}

open JetWord

/-- For inputs with momentum zero: the map from the space of the outputs to the space `Local` of the
interactions on the defect, which is induced by the identity of the operators. -/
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

/-- The output of the graph `A` with the letters `a i` at the vertices `ρ i`: the contraction of the
edges, as an interaction on the defect with the momentum `tangent μ`. -/
def exterior (odd : ι → Bool) (D : Finset (Fin (n+1))) (hc : 0 < r+s)
    (μ : Fin (n+1) → Lambda.Mom (h+r)) (t : ℕ)
    (a : Fin k → ι) (ρ : Fin k → Fin (n+1)) (A : Graph (n+1) m) (hk : 0 < k) :=
  (Lambda.opTotals (jetOdd odd r) (tangent μ)).mkQ.comp
    ((packOp odd h t r a hk).comp (act D A ρ μ t hc))

/-- **The contribution of the matching `p`** of the letters `a i` to the bracket of inputs with the
momenta `μ v`, as a linear function of a polynomial in the derivatives of the letters. It contains
the pairings with the Koszul sign, the power of the loop parameter and the coefficient `b`. -/
def term {w : Fin l → Fin (n+1)} (p : Matching w) :
    Jets (Fin l) (h+r) →ₗ[ℂ] Lambda.Classes (jetOdd G.odd r) (tangent μ) ⊗[ℂ] R :=
  if hp : (graph p).Connected ∧ 0 < (unused p).card then
    wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
      (TensorProduct.mk ℂ _ R |>.flip (ℏ ^ loops (n+1) p.val.card * b)).comp
        ((exterior G.odd D hc μ t (a ∘ freeLabel p) (freeOwner p) (graph p) hp.2).comp
          (arrange p).toLinearMap)
  else 0

/-- The value of `term` on a polynomial `P`. It is zero if the graph is not connected or no letter
is left over. -/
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

/-- The space of the values of a bracket of inputs with the momenta `μ v`: the interactions on the
defect with the momentum `tangent μ`, with coefficients in `R`. -/
abbrev Target (odd : ι → Bool) (h r : ℕ) (μ : Fin (n+1) → Mom (h+r)) (R : Type)
    [Ring R] [Algebra ℂ R] := Classes (jetOdd odd r) (tangent μ) ⊗[ℂ] R

end HTProof.Pairing.Defect.Momentum

end

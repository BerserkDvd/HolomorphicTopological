module

public import HTProof.Fields.DefectLambdaModes
public import HTProof.Universal.DefectMarkedAction

/-!
# Tangential totals are the only ambiguity in each normal coefficient

Section 7, F3. Use the same finite linear map for all test momenta.
The normalization of the probe volume cancels against a zero value.
-/
@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Momentum
open MvPolynomial Graph Graph.Defect Operator TensorProduct MeasureTheory
open scoped Classical
variable {ι R : Type} {n m k h t r s l : ℕ}

variable (b : Fin n → Fin r → ℕ)

def part (h : ℕ) : Jets (Fin n) (h+r) →ₗ[ℂ] Jets (Fin n) h :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    if b = normalIndex d then monomial (tangentIndex d) 1 else 0

theorem part_monomial (d : Fin n × Fin (h+r) →₀ ℕ) :
    part b h (monomial d 1) =
      if b = normalIndex d then monomial (tangentIndex d) 1 else 0 :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d

variable (v : Fin n) (p : Fin n × Fin h → ℂ)

def volumeCoeff (v : Fin n) (h t : ℕ) :=
  Grassmann.coeff Finset.univ (posEmbed (m := 0)
    (partialPull (fun _ : Fin n => (0 : Fin 1)) (probeVolume v h t)))

theorem vertex_part (t s : ℕ) (P : Jets (Fin n) (h+r)) :
    vertexJet (probeForm v p t) (part b h P) =
      (vertexFactor h * volumeCoeff v h t) * Graph.Defect.action (test v p b t s) P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add,mul_add]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm _ c]
    refine congrArg (c * ·) ?_
    rw [part_monomial,test,mixed_separated _ (mode_diff v p b) (mode_support v p b) _ (Fin.pos v),
      scalar_root]
    simp only [mode_product,mul_one]
    split
    · rw [probeForm,vertex_separated _ (mode_smooth v p) (mode_compact v p),
        integral_mul_const,volumeCoeff]
      ring
    · simp

include v in
theorem part_mem (P : Jets (Fin n) (h+r))
    (he : ∀ a : Probe n h t r s, Graph.Defect.action a P = 0) :
    part b h P ∈ totals (Fin n) h := by
  apply (probeForm_kernel v t _).mp
  intro p _
  rw [vertex_part b v p t s,he,mul_zero]

end HTProof.Pairing.Defect.Momentum
end

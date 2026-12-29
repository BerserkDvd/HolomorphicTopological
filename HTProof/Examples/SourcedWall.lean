module

public import HTProof.Defect.Background
public import HTProof.Defect.Interface

/-!
# A source on an interface is a jump

Layer D, for statements D13 and D21 of `SPEC.md`. The bulk is `ℂ^h × ℝ^(t+1)` with a density
`F = ∑ b_a Q^a + W` which is linear in the momenta and defines a theory. Let `O` be an operator
without momenta, which is the first one of a descent along the interface `u = 0`. In
`Defect/Background.lean` a coupling which depends on the position is described by a field `e` of the
bulk with a source `f ⊗ k` on the defect. For an interface `e` stands for `-(k/2) sign u`. In
`Defect/Interface.lean` the couplings of the bulk are different on the two sides, and step functions
occur in the integrals. The two descriptions are equivalent (`solution_wall_iff`): with a coupling
`δ` on the interface which contains no momenta of the bulk,

* the couplings `(F + e O + …) ⊗ x` in the bulk and `δ + f ⊗ k` on the defect are a theory with a
  defect if and only if
* the couplings `F ⊗ x + ½ O ⊗ x k` for `u < 0` and `F ⊗ x - ½ O ⊗ x k` for `u > 0` and `δ` on the
  interface are a theory with an interface.

The proof compares the two criteria, `Defect.Background.solution_iff` and
`Defect.Interface.solution_jump_iff`, which are proved independently of each other.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator TensorProduct
open Operator.PairingData
open Operator.MomentumData (Descent)
open scoped Classical

/-! ### The comparison -/

namespace Examples.SourcedWall

open Defect.Intrinsic
open HTProof.Defect.Background
open Defect.Intrinsic.Wall (jumpCoupling)
open HTProof.Defect.Interface (solution_jump_iff)

variable {κ ν R : Type} [Fintype κ] [Ring R] [Algebra ℂ R] {h t : ℕ} {q : κ → Bool}
  {A : PairingData ν h t} {D : MomentumData (h+0) (t+1) q}
  (X : Descent (h := h) (r := 0) (t := t) (s := 1) D)
  (hF : (cotangent (h+0) (t+1) q).Consistent D.density) {P : Parameters R} {x k : R}
  (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : P.parity k = k)

omit [Fintype κ] in
/-- The parity of the operator `O` is that of a density in the bulk. -/
theorem operator_parity (z : ℂ) :
    Homogeneous (cotangentOdd (h+0) (t+1) q) (h+0+(t+1)) (z • X.operator ∅) :=
  ((X.parity ∅).congr (by congr 1)).smul z

/-- **The coupling `F ⊗ x + z O ⊗ x k`** on one side of the interface. -/
abbrev sideCoupling (z : ℂ) : (cotangent (h+0) (t+1) q).SpaceAt P (h+0+(t+1)) :=
  jumpCoupling D hx hx' (P.ideal.mul_mem_right k hx) (by rw [map_mul, hx', hk])
    (operator_parity X z)

/-- **A source on an interface is a jump.** The bulk with the field `e` and the interface with the
source `f ⊗ k` are a theory with a defect if and only if the couplings `F ⊗ x + ½ O ⊗ x k` for
`u < 0` and `F ⊗ x - ½ O ⊗ x k` for `u > 0` are a theory with an interface. This is the coefficient
`-(k/2) sign u` of `O`. -/
theorem solution_wall_iff (hA : A.fields.Compatible) (hd : 0 < h+t)
    {δ : FiniteCoupling (r := 0) (s := 1) (cotangent (h+0) (t+1) q) A P}
    (hδ : NoMomenta (r := 0) (s := 1) δ) :
    HTProof.Defect.Solution (HTProof.Defect.Background.theory fun _ : Unit => X) A hd one_pos
        (consistent (fun _ : Unit => X) hF).compatible P (bulk (fun _ : Unit => X) hF hx hx')
          (defect (fun _ : Unit => X) δ (plainSources fun _ => k)
            (plainSources_even fun _ => hk)) ↔
      HTProof.Defect.Interface.Solution (cotangent (h+0) (t+1) q) A hd (cotangent_compatible _ _ _)
        P (sideCoupling X hx hx' hk (2 : ℂ)⁻¹) (sideCoupling X hx hx' hk (-(2 : ℂ)⁻¹)) δ := by
  have hb := X.base ∅
  have hO : (cotangent (h+0) (t+1) q).localClass (D.charge (X.operator ∅)) = 0 := by
    rw [X.closed, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, PairingData.localClass_derivative, smul_zero]
  have hz (z : ℂ) : (cotangent (h+0) (t+1) q).localClass (D.charge (z • X.operator ∅)) ⊗ₜ[ℂ]
      (x * (x * k)) = 0 := by
    rw [map_smul, map_smul, hO, smul_zero, zero_tmul]
  rw [solution_iff (fun _ : Unit => X) hF hx hx' hA hd one_pos _ _ hδ,
    solution_jump_iff A hd hA D hF (Subalgebra.smul_mem _ hb _) (Subalgebra.smul_mem _ hb _) _ _ hx
      hx' _ _ hδ, inflow_plainSources, Fintype.sum_unique, and_iff_right (hz _),
    and_iff_right (hz _), ← sub_smul, show -(2 : ℂ)⁻¹ - (2 : ℂ)⁻¹ = -1 by norm_num, map_smul,
    map_smul, ← smul_tmul', smul_smul,
    show (-1 : ℂ) ^ (h+t) * -1 = (-1) ^ (h+0+(t+1)) by rw [← pow_succ]; congr 1]
  exact Eq.congr_left (add_comm _ _)

end Examples.SourcedWall

end HTProof.Pairing
end

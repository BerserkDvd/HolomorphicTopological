module

public import HTProof.Fields.DefectRestrict

/-!
# The restriction of operators to a defect is injective

Layer F, for statements D8 and D9 of `SPEC.md`. The restriction of a local operator of the bulk to a
defect with fields of its own is given by the restrictions of the jets of the fields, with their
derivatives normal to the defect. So the operator is determined by its restriction
(`restrictOp_injective`), and `extendOp` is a left inverse of the restriction. For defects without
fields of their own see `Defect.Oriented.restrictEquiv` in `Examples/DefectPoint.lean`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Defect.Intrinsic

open Operator
open scoped Classical

section Restriction

variable {ι κ : Type} {h t r s : ℕ} (G : PairingData ι (h+r) (t+s))

variable (A : PairingData κ h t)

/-- The left inverse of the restriction to the defect. The jets of a letter `(φ^i, n)` become jets
of `φ^i`, and the fields of the defect become zero. -/
def extendOp : Alg (Defect.Intrinsic.theory G.odd A r).odd h →ₐ[ℂ] Alg G.odd (h+r) :=
  Operator.lift _ (fun x q => Sum.elim (fun b => jet G.odd b.1 (Fin.append q b.2)) (fun _ => 0) x)
    (by
      rintro (b | b) (c | c) p q
      · exact commute G.odd b.1 c.1 _ _
      · exact (mul_zero _).trans (by simp)
      · exact (zero_mul _).trans (by simp)
      · exact (zero_mul _).trans (by simp))

theorem extendOp_restrict (x : Alg G.odd (h+r)) : extendOp G A (restrictOp G A x) = x := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [restrictOp_jet]
    refine (lift_jet _ _ _ _ _).trans ?_
    change jet G.odd i (Fin.append _ _) = _
    congr 1
    funext a
    induction a using Fin.addCases <;> simp
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- An operator of the bulk is determined by its restriction to the defect. -/
theorem restrictOp_injective : Function.Injective (restrictOp (r := r) (s := s) G A) :=
  Function.LeftInverse.injective (extendOp_restrict G A)

theorem partialJet_restrict (c : κ) (q : Fin h → ℕ) (x : Alg G.odd (h+r)) :
    Operator.partialJet (Defect.Intrinsic.theory G.odd A r).odd (.inr c) q (restrictOp G A x) =
      0 := by
  induction x using Operator.induction G.odd with
  | c z => rw [AlgHom.commutes, partialJet_scalar]
  | j i p => rw [restrictOp_jet, partialJet_jet, ite_eq_right fun h => Sum.inl_ne_inr h.1]
  | mul x y hx hy => rw [map_mul, partialJet_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Restriction

end HTProof.Pairing.Defect.Intrinsic
end

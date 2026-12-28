module

public import HTProof.Fields.GradedPermutation

/-!
# Permuting inputs before insertion

Layer F, statement F1. The symmetry of the bracket with coefficients
holds at the level of each output word modulo its total derivatives.
Thus one can permute the inputs of the first operation before using
the result as a marked input, even when the field parities differ.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {n l H T : ℕ} {ι R : Type} [Ring R] [Algebra ℂ R]
  {w : Fin l → Fin (n+1)} (π : Equiv.Perm (Fin (n+1))) (p : Matching w) (P : Jets (Fin l) H)

theorem jetClass_relabel (T : ℕ) :
    jetClass _ _ (wickJet (relabel π w p) T P) =
      permSign π (H+T) • jetClass _ _ (wickJet p T P) := by
  change jetClass (unused p).card H (wickJet (relabel π w p) T P) = _
  erw [← map_smul,jetClass,Submodule.mkQ_apply,Submodule.mkQ_apply]
  exact (Submodule.Quotient.eq _).mpr (applyI_rename π (freeOwner p) (graph p) T (arrange p P))

theorem laman_relabel :
    (graph (relabel π w p)).Laman H T ↔ (graph p).Laman H T := by
  rw [graph_relabel]
  refine ⟨fun hl => ?_,laman_rename _ π⟩
  have hh := laman_rename _ π⁻¹ hl
  erw [← permVertices_mul (graph p) π⁻¹ π,inv_mul_cancel,permVertices_one] at hh
  exact hh

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
  (h : R)

theorem output_relabel :
    G.output a 1 (relabel π w p) P =
      (fieldMove (count (oddPlaces G.odd a) w) π * permSign π (H+T)) • G.output a 1 p P := by
  rw [output,output,laman_relabel]
  split
  · rename_i hp
    rw [ite_eq_left (show p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty from hp),
      wickFactor_mixed,jetClass_relabel,one_pow,one_pow,one_smul,one_smul]
    erw [smul_smul,smul_smul]
    congr 1
    ring
  · rename_i hp
    rw [ite_eq_right (show ¬(p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty)
      from hp),smul_zero]
    rfl

theorem gradedOutput_permute (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) :
    G.gradedOutput (count (oddPlaces G.odd a) w ∘ π.symm) (t ∘ π.symm) (r ∘ π.symm)
      a h (relabel π w p) P =
      G.gradedOutput (count (oddPlaces G.odd a) w) t r a h p P := by
  rw [gradedOutput,gradedOutput,loopOutput,loopOutput,output_relabel]
  erw [← TensorProduct.smul_tmul',
    map_smul,collect_permute _ _ _ π hp hr]
  conv_rhs => rw [times_smul]
  rfl

end Operator.PairingData
end HTProof.Pairing
end

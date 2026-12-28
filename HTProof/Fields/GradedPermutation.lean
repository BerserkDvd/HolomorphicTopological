module

public import HTProof.Fields.CoefficientPermutation
public import HTProof.Fields.GradedCoupling

/-!
# Symmetry of the bracket on words with coefficients

Layer F, statements F1 and F2. For homogeneous words of total
degree d, a permutation of vertices can reverse edges and change
the root. Its field sign and its graph sign account exactly for
the new order of the coefficients.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Graph Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {l n H T : ℕ} {ι R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  {D : Derivatives H A} {w : Fin l → Fin (n+1)} (π : Equiv.Perm (Fin (n+1)))
  (s : Finset (Fin l)) (η : Edge l → ℂ) (L : Letters D l) (hbar : A)

theorem wickFactor_mixed (p : Matching w) :
    wickFactor s η (relabel π w p) = fieldMove (count s w) π * wickFactor s η p := by
  have hs : signs s (grouped (π ∘ w)) (grouped w) = fieldMove (count s w) π := by
    rw [signs_symm,signs_grouped_inversions]; rfl
  rw [wickFactor,wickFactor,← hs,← mul_assoc,signs_trans]
  rfl

theorem wickTerm_mixed (hh : ∀ i, D.D i hbar = 0) (p : Matching w) (P : Jets (Fin l) H) :
    wickTerm (relabel π w p) s η L hbar T P -
        (fieldMove (count s w) π * permSign π (H+T)) • wickTerm p s η L hbar T P ∈
      outputDerivatives D := by
  have hr := applyI_rename π (freeOwner p) (graph p) T (arrange p P)
  have he := (freeLetters p L).realize_mem hr
  rw [map_sub,map_smul] at he
  have hm := (outputDerivatives D).smul_mem
    (diagonal (H+T) (n+1) * (fieldMove (count s w) π * wickFactor s η p)) he
  rw [smul_sub,smul_smul,show diagonal (H+T) (n+1) * (fieldMove (count s w) π *
      wickFactor s η p) * permSign π (H+T) =
      (fieldMove (count s w) π * permSign π (H+T)) *
        (diagonal (H+T) (n+1) * wickFactor s η p) by ring] at hm
  have hv := mul_constant_mem (derivative_const_pow hbar hh (loops (n+1) p.val.card)) hm
  rw [mul_sub] at hv
  rw [wickTerm_apply,wickTerm_apply,wickFactor_mixed,← mul_smul_comm,smul_smul]
  exact hv

theorem wickBracket_mixed (hh : ∀ i, D.D i hbar = 0) (P : Jets (Fin l) H) :
    (outputDerivatives D).mkQ (wickBracket (π ∘ w) s η L hbar T P) =
      (fieldMove (count s w) π * permSign π (H+T)) •
        (outputDerivatives D).mkQ (wickBracket w s η L hbar T P) := by
  rw [← map_smul,Submodule.mkQ_apply,Submodule.mkQ_apply]
  apply (Submodule.Quotient.eq _).mpr
  rw [wickBracket,wickBracket,LinearMap.sum_apply,LinearMap.sum_apply,
    ← (relabel π w).sum_comp,Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun p _ => wickTerm_mixed π s η L hbar hh p P

namespace Operator.PairingData

variable (G : PairingData ι H T) (a : Fin l → ι) (P : Jets (Fin l) H) (h : R) (hd : 0 < H+T)

theorem loopBracket_mixed (hG : G.fields.Compatible) :
    G.loopBracket h (Tuple.monotone_sort (π ∘ w)) hd (G.groupedInput a (π ∘ w) P) =
      (fieldMove (count (oddPlaces G.odd a) w) π * permSign π (H+T)) •
        G.loopBracket h (Tuple.monotone_sort w) hd (G.groupedInput a w P) := by
  rw [← map_smul]
  apply loopBracket_eq
  intro c
  rw [map_smul,bracket_regroup _ _ _ _ hG,bracket_regroup _ _ _ _ hG,
    ← project_mk,← project_mk,wickBracket_mixed _ _ _ _ _ (fun i => derivative_scalar _ i c),
    map_smul]

theorem gradedBracket_permute (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
    (hG : G.fields.Compatible) (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hr : SuperCommutes t r) :
    G.gradedBracket (count (oddPlaces G.odd a) w ∘ π.symm) (t ∘ π.symm) (r ∘ π.symm) h
        (Tuple.monotone_sort (π ∘ w)) hd (G.groupedInput a (π ∘ w) P) =
      G.gradedBracket (count (oddPlaces G.odd a) w) t r h
        (Tuple.monotone_sort w) hd (G.groupedInput a w P) := by
  rw [gradedBracket,gradedBracket,LinearMap.comp_apply,LinearMap.comp_apply,
    loopBracket_mixed _ _ _ _ _ _ hG,collect_permute _ _ _ π hp hr,times_smul,map_smul]

end Operator.PairingData
end HTProof.Pairing
end

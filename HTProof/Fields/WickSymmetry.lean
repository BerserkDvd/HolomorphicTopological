module

public import HTProof.Fields.WickBracket

/-!
# Symmetry in the input vertices

Layer F, statements F1 and F2. A change of the dependent vertex is
invisible modulo total derivatives. For inputs of parity d the signs
from the fields and from the graph cancel, term by term. The labels
of the individual letters stay fixed in this permutation.
-/

@[expose] public section

namespace HTProof.Pairing

open Koszul
open scoped Classical

variable {n l H T : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {d : Derivatives H A}
  {w : Fin l → Fin (n+1)} {s : Finset (Fin l)} (π : Equiv.Perm (Fin (n+1)))
  (η : Edge l → ℂ) (L : Letters d l) (hbar : A)

theorem wickTerm_permute (hw : Parity s w (H+T)) (hh : ∀ a, d.D a hbar = 0)
    (p : Matching w) (P : Jets (Fin l) H) :
    wickTerm (relabel π w p) s η L hbar T P - wickTerm p s η L hbar T P ∈
      outputDerivatives d := by
  have hr := applyI_rename π (freeOwner p) (graph p) T (arrange p P)
  have h := (freeLetters p L).realize_mem hr
  rw [map_sub, map_smul] at h
  have hm := (outputDerivatives d).smul_mem
    (diagonal (H+T) (n+1) * (permSign π (H+T) * wickFactor s η p)) h
  rw [smul_sub, smul_smul,
    show diagonal (H+T) (n+1) * (permSign π (H+T) * wickFactor s η p) * permSign π (H+T) =
      diagonal (H+T) (n+1) * wickFactor s η p by
        calc
          _ = diagonal (H+T) (n+1) * wickFactor s η p *
              (permSign π (H+T) * permSign π (H+T)) := by ring
          _ = _ := by rw [permSign_sq, mul_one]] at hm
  have hw' := mul_constant_mem (derivative_const_pow hbar hh (loops (n+1) p.val.card)) hm
  rw [mul_sub] at hw'
  rw [wickTerm_apply, wickTerm_apply, wickFactor_relabel π hw]
  exact hw'

/-- The bracket on a fixed list of letters is independent of the
numbering of the input vertices, including the choice of root. -/
theorem wickBracket_permute (hw : Parity s w (H+T)) (hh : ∀ a, d.D a hbar = 0)
    (P : Jets (Fin l) H) :
    (Submodule.Quotient.mk (wickBracket (π ∘ w) s η L hbar T P) : A ⧸ outputDerivatives d) =
      Submodule.Quotient.mk (wickBracket w s η L hbar T P) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [wickBracket, wickBracket, LinearMap.sum_apply, LinearMap.sum_apply,
    ← (relabel π w).sum_comp, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun p _ => wickTerm_permute π η L hbar hw hh p P

end HTProof.Pairing

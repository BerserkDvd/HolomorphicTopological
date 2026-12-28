module

public import HTProof.Fields.WordFibres
public import HTProof.Fields.GradedPermutation
public import HTProof.Fields.FiniteEta

/-!
# Permuting words of varying lengths

Layers F and D, statements F1 and D1. The bracket computed from a
new concatenation of the words agrees with the relabelled bracket
on the original letters. This includes the case of a change of root.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Koszul TensorProduct MvPolynomial
open scoped Classical

variable {n l H T : ℕ} {ι R : Type} [Ring R] [Algebra ℂ R]

theorem rename_tensorJets (u : Fin l → MvPolynomial (Fin H) ℂ) (π : Equiv.Perm (Fin l)) :
    rename (Prod.map π.symm id) (tensorJets u) = tensorJets (u ∘ π) := by
  rw [tensorJets,map_prod,tensorJets]
  refine Fintype.prod_equiv π.symm _ _ fun i => ?_
  rw [rename_rename,Function.comp_apply,Equiv.apply_symm_apply]
  rfl

namespace Operator.PairingData

open JetWord

variable (G : PairingData ι H T) (hd : 0 < H+T) (h : R)
  (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)

theorem wordBracket_group (w : Fin l → Fin (n+1)) (a : Fin l → ι)
    (u : Fin l → MvPolynomial (Fin H) ℂ) (hr : ∀ i, Reads w a u i (x i)) :
    G.gradedBracket (degree G.odd ∘ x) t r h (Tuple.monotone_sort w) hd
      (G.groupedInput a w (tensorJets u)) = G.wordBracket hd x t r h := by
  rw [groupedInput,rename_tensorJets]
  exact reads_unique _ _ _ x (Tuple.monotone_sort w) (fun i => reads_sort _ _ _ (hr i))
    (fun {_} v b z hv => G.gradedBracket (degree G.odd ∘ x) t r h hv hd
      (inputWord G.odd v b (tensorJets z)))

theorem wordBracket_permute (π : Equiv.Perm (Fin (n+1))) (hG : G.fields.Compatible)
    (hp : TotalParity (degree G.odd ∘ x) t (H+T)) (hr : SuperCommutes t r) :
    G.wordBracket hd (x ∘ π.symm) (t ∘ π.symm) (r ∘ π.symm) h =
      G.wordBracket hd x t r h := by
  have ha (i) : Reads (π ∘ JetWord.owner x) (labels x) (jets x) i ((x ∘ π.symm) i) := by
    refine ⟨place x (π.symm i),place_strict x _,?_,labels_place x _,jets_place x _,?_⟩
    · simp [owner_place]
    · intro j hj
      exact place_surj x ((Equiv.eq_symm_apply π).mpr hj)
  have he := G.gradedBracket_permute (w := JetWord.owner x) π (labels x) (tensorJets (jets x))
    h hd t r hG (by rw [count_owner]; exact hp) hr
  rw [count_owner] at he
  rw [← G.wordBracket_group hd h _ _ _ _ _ _ ha,
    ← G.wordBracket_group hd h x t r _ _ _ (reads_owner x)]
  exact he

end Operator.PairingData
end HTProof.Pairing
end

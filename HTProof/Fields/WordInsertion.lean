module

public import HTProof.Fields.MarkInput
public import HTProof.Fields.MatchOutput

/-!
# Composing brackets of two independent tuples

Layers F and D, statements F1 and D1. Expand one bracket into its
terms and use each as the final input of a second bracket. The
inner tuple can be supplied as a subsequence of a longer word.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T j k l : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h z : R)
  (y : Fin j → JetWord ι H) (d : Fin j → ℕ) (c : Fin j → R)
  (x : Fin (k+1) → JetWord ι H) (t : Fin (k+1) → ℕ) (r : Fin (k+1) → R)

def wordInsertion : In G.odd H ⊗[ℂ] R :=
  ∑ s : G.MatchTerm x, G.markInput hd h z y d c (G.matchWord x s) (∑ i, t i)
    (G.matchCoeff x t r h s)

variable (w : Fin l → Fin (k+1)) (a : Fin l → ι) (P : Jets (Fin l) H)

theorem positive_output (q : Matching w) (hn : G.output a 1 q P ≠ 0) :
    0 < (unused q).card := by
  unfold output at hn
  split at hn
  · rename_i hq
    exact Finset.card_pos.mpr hq.2.2
  · exact (hn rfl).elim

def letterInsertion : In G.odd H ⊗[ℂ] R :=
  ∑ q : Matching w, if hn : G.output a 1 q P ≠ 0 then
    let U := G.outputPolynomial a q P
    let s := h ^ loops (k+1) q.val.card * collect (count (oddPlaces G.odd a) w) t r Finset.univ
    ∑ m : U.support, G.markInput hd h z y d c
      (survivingWord (a ∘ freeLabel q) (G.positive_output w a P q hn) (separate m.val))
      (∑ i, t i) (U.coeff m.val • s)
    else 0

theorem wordInsertion_eq :
    G.wordInsertion hd h z y d c x t r =
      G.letterInsertion hd h z y d c t r (JetWord.owner x) (labels x) (tensorJets (jets x)) := by
  rw [wordInsertion,Fintype.sum_sigma,letterInsertion,count_owner]
  let f := fun q : Matching (JetWord.owner x) =>
    if hn : G.output (labels x) 1 q (tensorJets (jets x)) ≠ 0 then
      let U := G.outputPolynomial (labels x) q (tensorJets (jets x))
      ∑ m : U.support, G.markInput hd h z y d c
        (survivingWord (labels x ∘ freeLabel q)
          (G.positive_output _ _ _ q hn) (separate m.val))
        (∑ i, t i) (U.coeff m.val • G.matchWeight x t r h q)
    else 0
  change _ = ∑ q, f q
  refine Eq.trans (b := ∑ q ∈ G.activeMatches x, f q) ?_ ?_
  · rw [← Finset.sum_coe_sort (G.activeMatches x) f]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [f]
    rw [dite_eq_left ((G.active_iff x q.val).mp q.prop)]
    rfl
  · refine Finset.sum_subset (f := f) (Finset.subset_univ _) ?_
    intro q _ hq
    rw [G.active_iff] at hq
    exact dite_eq_right hq

theorem wordInsertion_reads (u : Fin l → MvPolynomial (Fin H) ℂ) (hm : Monotone w)
    (hr : ∀ i, Reads w a u i (x i)) :
    G.wordInsertion hd h z y d c x t r =
      G.letterInsertion hd h z y d c t r w a (tensorJets u) := by
  rw [wordInsertion_eq]
  exact (reads_unique w a u x hm hr
    (fun {_} v b U _ => G.letterInsertion hd h z y d c t r v b (tensorJets U))).symm

end HTProof.Pairing.Operator.PairingData
end

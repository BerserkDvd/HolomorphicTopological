module

public import HTProof.Fields.WordInsertion
public import HTProof.Fields.ThetaSquare

/-!
# Identifying each cut with a pair of Taylor tuples

Layers F and D, statements F1 and D1. For a chosen nonempty
subset of vertices, evaluate the two ordinary brackets with their
independent input lists. Before summation over subsets the result
is the contribution of this cut to the labelled square.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing.Operator.PairingData

open Graph JetWord Koszul TensorProduct LoopPolynomial
open scoped Classical

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T n k l : ℕ}
  (G : PairingData ι H T) (hd : 0 < H+T) (h z : R)
  (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R)
  {w : Fin l → Fin (n+1)} (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ)
  {B : Finset (Fin (n+1))} {hB : B.card = k+1} (q : Matching (sectionOwner w hB))
  (P : Jets (Fin (sectionSet w B).card) H)

theorem insert_sum (hr : ∀ i, Reads w a u i (x i))
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T))
    (hn : G.output (a ∘ sectionLabel w B) 1 q P ≠ 0) :
    let e := Bᶜ.orderEmbOfFin rfl
    let i := B.orderEmbOfFin hB
    let U := G.outputPolynomial (a ∘ sectionLabel w B) q P
    let s := h ^ loops (k+1) q.val.card *
      collect (count (oddPlaces G.odd a) w ∘ i) (t ∘ i) (r ∘ i) Finset.univ
    (∑ m : U.support, G.markInput hd h z (x ∘ e) (t ∘ e) (r ∘ e)
      (survivingWord (a ∘ sectionLabel w B ∘ freeLabel q)
        (G.positive_output _ _ _ q hn) (separate m.val))
      (∑ j ∈ B, t j) (U.coeff m.val • s)) =
    G.insertClass hd h a t r q (tensorJets (u ∘ sectionLabel w Bᶜ))
      (G.thetaOutput a t r h z q P) := by
  dsimp only
  conv_rhs =>
    rw [thetaOutput,selectedOutput,gradedOutput,loopOutput,times_tmul,
      LinearMap.lTensor_tmul,LinearMap.mulLeft_apply,TensorProduct.smul_tmul',
      TensorProduct.smul_tmul,← G.outputPolynomial_class,← separate_sum
        (G.outputPolynomial (a ∘ sectionLabel w B) q P),map_sum,TensorProduct.sum_tmul,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [markInput_smul,G.markInput_class hd h z a t r q x u hr hp P hn,
    map_smul,← TensorProduct.smul_tmul',map_smul]
  rfl

theorem insertion_block (hB : B.card = k+1) (hm : Monotone w)
    (hr : ∀ i, Reads w a u i (x i))
    (hp : TotalParity (count (oddPlaces G.odd a) w) t (H+T)) :
    let e := Bᶜ.orderEmbOfFin rfl
    let i := B.orderEmbOfFin hB
    G.wordInsertion hd h z (x ∘ e) (t ∘ e) (r ∘ e) (x ∘ i) (t ∘ i) (r ∘ i) =
      G.thetaBlock w a t r h z hd hB (tensorJets (u ∘ sectionLabel w B))
        (tensorJets (u ∘ sectionLabel w Bᶜ)) := by
  dsimp only
  have he : ∑ j, (t ∘ B.orderEmbOfFin hB) j = ∑ j ∈ B, t j := by
    rw [← Finset.sum_coe_sort B t]
    exact Fintype.sum_equiv (B.orderIsoOfFin hB).toEquiv _ _ fun _ => rfl
  rw [G.wordInsertion_reads hd h z _ _ _ (x ∘ B.orderEmbOfFin hB) _ _ (sectionOwner w hB) (a ∘ sectionLabel w B)
    (u ∘ sectionLabel w B) (section_mono w hB hm) (fun j => reads_section hB j (hr _)),
    letterInsertion,thetaBlock]
  refine Finset.sum_congr rfl fun q _ => ?_
  split
  · rename_i hn
    dsimp only
    rw [section_count,he]
    exact G.insert_sum hd h z x t r a u q _ hr hp hn
  · rename_i hn
    simp [thetaOutput,selectedOutput,gradedOutput,loopOutput,not_not.mp hn]

end HTProof.Pairing.Operator.PairingData
end

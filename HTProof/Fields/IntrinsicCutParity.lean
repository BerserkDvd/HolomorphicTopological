module

public import HTProof.Fields.IntrinsicWickSplit

/-!
# Parity of the output on an arbitrary tight cluster

Section 7, F1 and D3. The sum of suspended degrees over internal
edges is the parity of the input volumes plus the root volume and
one extra differential. This includes an unmarked inner graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul
open Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

def suspended (h t r s : ℕ) :=
  reduced (Graph.Defect.Intrinsic.edgeDegree E h t r s)

theorem cut_sum :
    ∑ e ∈ G.edgeSet C, suspended E h t r s e =
      innerDegree G E C h t r s + (G.edgeSet C).card := by
  let I := (List.finRange m).filter fun e => e ∈ G.edgeSet C
  have hn : I.Nodup := (List.nodup_finRange _).filter _
  have hu : I.toFinset = G.edgeSet C := by ext; simp [I]
  have hl : I.length = (G.edgeSet C).card := by rw [← hu,List.toFinset_card_of_nodup hn]
  rw [← show I.toFinset.sum (suspended E h t r s) =
        (G.edgeSet C).sum (suspended E h t r s) by rw [hu],
    List.sum_toFinset _ hn,suspended,sum_reduced,hl]
  unfold I
  rw [inner_degrees,sum_degrees,innerDegree]

theorem cut_parity (ht : Graph.Defect.Intrinsic.tau D G E C h t r s = 0) :
    (-1 : ℂ)^((∑ i ∈ C, profile D h t r s i) + (rootDegree D C h t r s+1)) =
      (-1)^(∑ e ∈ G.edgeSet C, suspended E h t r s e) := by
  have hi : Graph.Defect.Intrinsic.tau (Graph.Defect.innerMarks D C)
      (G.induced C) (innerSpecies G E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,Graph.Defect.liftSet_top]
  have hh := dir_tight_eq _ _ _ hi
  simp only [Graph.Defect.dir_card,Graph.Defect.root_card,Graph.Defect.innerMarks_nonempty] at hh
  have hsum : (∑ i ∈ C, profile D h t r s i) + (G.edgeSet C).card =
      innerDegree G E C h t r s + 1 + rootDegree D C h t r s := by
    rw [show profile D h t r s = Graph.Defect.width D h t r s by rfl,Graph.Defect.inner_width]
    exact hh
  have he : (∑ i ∈ C, profile D h t r s i) + (rootDegree D C h t r s+1) +
        2*(G.edgeSet C).card =
      innerDegree G E C h t r s + (G.edgeSet C).card + 2*(rootDegree D C h t r s+1) := by omega
  have hp := congrArg ((-1 : ℂ)^ ·) he
  rw [pow_add,pow_add _ _ (2*(rootDegree D C h t r s+1)),
    (even_two.mul_right _).neg_one_pow,(even_two.mul_right _).neg_one_pow,mul_one,mul_one] at hp
  rwa [cut_sum]

theorem output_sign (ht : Graph.Defect.Intrinsic.tau D G E C h t r s = 0)
    {f u : Fin n → ℕ} (hp : Profile f u (profile D h t r s)) :
    (-1 : ℂ)^((∑ i ∈ C, f i) + (rootDegree D C h t r s+1 + ∑ i ∈ C, u i)) =
      (-1 : ℂ)^(∑ e ∈ G.edgeSet C, suspended E h t r s e) := by
  rw [add_comm (rootDegree D C h t r s+1),← add_assoc,pow_add,profile_sum _ _ _ C hp,
    ← pow_add,cut_parity D C G E ht]

end HTProof.Pairing.Defect.Intrinsic
end

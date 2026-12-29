module

public import HTProof.Fields.DefectDegree
public import HTProof.Universal.IntrinsicWickPhase

/-!
# The parity of the letters which remain from a contracted set of vertices

Layer F, for statement D8 of `SPEC.md`, section 7. Let `G` be a graph and `C` a set of its vertices
with `τ(G[C]) = 0`. A vertex has the dimension of the bulk or of the defect (`width`), and an edge
the dimension of the bulk for a bulk edge and that of the defect for a defect edge. If `C` is
contracted, the new vertex has the dimension of the defect if `C` meets the defect, and the
dimension of the bulk if not (`rootDegree`).

* `suspended` is the dimension of an edge plus one. It has the parity of the degree of the
  propagator, which is the dimension minus one.
* `cut_parity`: the sum of the dimensions of the vertices in `C`, the dimension of the new vertex
  and one has the parity of the sum of `suspended` over the edges in `C`.
* `output_sign`: this in terms of the numbers `f i` of the odd letters at the vertices and the
  parities `u i` of their coefficients. If the number of odd letters in each pair has the parity of
  `suspended`, it says that the odd letters which remain after the pairs in `C` are removed have the
  parity `rootDegree D C h t r s + 1 + ∑ i ∈ C, u i`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic
open Graph Koszul
open Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D C : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))

/-- The dimension of an edge plus one, `h+t+1` for a defect edge and `h+r+(t+s)+1` for a bulk edge.
It has the parity of the degree of the propagator. -/
def suspended (h t r s : ℕ) :=
  reduced (Graph.Defect.Intrinsic.edgeDegree E h t r s)

/-- The sum of `suspended` over the edges in `C` is the sum of their dimensions plus their
number. -/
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

/-- **The parity of a set `C` with `τ = 0`**: the sum of the dimensions of its vertices, the
dimension of the vertex which replaces it and one has the parity of the sum of the degrees of its
propagators. -/
theorem cut_parity (ht : Graph.Defect.Intrinsic.tau D G E C h t r s = 0) :
    (-1 : ℂ)^((∑ i ∈ C, width D h t r s i) + (rootDegree D C h t r s+1)) =
      (-1)^(∑ e ∈ G.edgeSet C, suspended E h t r s e) := by
  have hi : Graph.Defect.Intrinsic.tau (Graph.Defect.innerMarks D C)
      (G.induced C) (innerSpecies G E C) Finset.univ h t r s = 0 := by
    rwa [tau_inner,Graph.Defect.liftSet_top]
  have hh := dir_tight_eq _ _ _ hi
  simp only [Graph.Defect.dir_card,Graph.Defect.root_card,Graph.Defect.innerMarks_nonempty] at hh
  have hsum : (∑ i ∈ C, width D h t r s i) + (G.edgeSet C).card =
      innerDegree G E C h t r s + 1 + rootDegree D C h t r s := by
    rw [Graph.Defect.inner_width]
    exact hh
  have he : (∑ i ∈ C, width D h t r s i) + (rootDegree D C h t r s+1) +
        2*(G.edgeSet C).card =
      innerDegree G E C h t r s + (G.edgeSet C).card + 2*(rootDegree D C h t r s+1) := by omega
  have hp := congrArg ((-1 : ℂ)^ ·) he
  rw [pow_add,pow_add _ _ (2*(rootDegree D C h t r s+1)),
    (even_two.mul_right _).neg_one_pow,(even_two.mul_right _).neg_one_pow,mul_one,mul_one] at hp
  rwa [cut_sum]

/-- The same with `f i` odd letters at the vertex `i` and a coefficient of parity `u i`, if
`f i + u i` has the parity of the dimension of the vertex. -/
theorem output_sign (ht : Graph.Defect.Intrinsic.tau D G E C h t r s = 0)
    {f u : Fin n → ℕ} (hp : Profile f u (width D h t r s)) :
    (-1 : ℂ)^((∑ i ∈ C, f i) + (rootDegree D C h t r s+1 + ∑ i ∈ C, u i)) =
      (-1 : ℂ)^(∑ e ∈ G.edgeSet C, suspended E h t r s e) := by
  rw [add_comm (rootDegree D C h t r s+1),← add_assoc,pow_add,profile_sum _ _ _ C hp,
    ← pow_add,cut_parity D C G E ht]

end HTProof.Pairing.Defect.Intrinsic
end

module

public import HTProof.Fields.DefectSignEvaluation

/-!
# The term of a contracted subset of the vertices, with all signs

Layer F, for statement D3 of `SPEC.md` with a defect (section 7). In the anomaly there is a term for
each graph and each proper subset `B` of its vertices, in which the vertices in `B` come together.
It is a sum over the matchings `x` of letters at the vertices in `B` and over the matchings `y` of
the letters which are left over. `survivingTerm` is the term of such a pair. It is the value of the
graph of `y` on the contraction `first` for `x`, with the coefficients of both steps: `faceSign` for
the induced graph on `B`, `volumeSign` for the contracted graph, the pairings, the loops and the
coefficients of the vertices, with the sign `exteriorCrossing`. The result `signed_nested` says that
the sum of these terms is the term of `B` with the sign `faceSign` of the whole graph.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

open Koszul Operator JetWord Pairing.Defect

variable {ι σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {odd : ι → Bool} {l : ℕ} {w : Fin l → Fin (n+1)}
  (D B : Finset (Fin (n+1))) (hc : 0 < r+s)
  (φ : TestField odd (h+r) (t+s) σ J) (a : Fin l → ι) (S : Finset (Fin l)) (η : Edge l → ℂ)
  (u : Fin (n+1) → ℕ) (c : Fin (n+1) → R) (ℏ : R) (P : Jets (Fin l) (h+r)) (L : Λ)
  (x : Inside w B) (y : Next B x.val)

/-- The term of the pair of matchings `x` and `y`: the graph of `y` is evaluated on the contraction
for `x`, and the coefficients of both steps are multiplied. The sign `exteriorCrossing` is the one
for moving the coefficients of the vertices outside `B` past the output of `x`. -/
def survivingTerm : Response σ R :=
  (faceSign (innerMarks D B) h t r s * volumeSign (outerMarks D B) h t r s *
    (insideFactor B x S η * wickFactor (freeOdd x.val S) (freePair η x.val) y *
      exteriorCrossing B u (rootDegree D B h t r s))) •
    (exteriorValue φ (a ∘ freeLabel x.val ∘ freeLabel y) (freeOwner y) (outerMarks D B)
      (graph y) L (arrange y (first D B x t hc P)) ⊗ₜ[ℂ]
      (ℏ ^ loops (Bᶜ.card+1) y.val.card *
        (collect (count S w) u c Bᶜ * (ℏ ^ loops B.card x.val.val.card * collect (count S w) u c B))))

/-- **The sum over the pairs of matchings**: over the matchings of letters at the vertices in `B`
with a connected graph on `B`, and over the matchings of the letters which are left over with a
connected graph. -/
def survivingBlock : Response σ R :=
  ∑ i : Inside w B, if firstActive B i then
    ∑ j : Next B i.val, if (graph j).Connected ∧ 0 < (unused j).card then
      survivingTerm D B hc φ a S η u c ℏ P L i j else 0 else 0

variable (G : PairingData ι (h+r) (t+s)) (ψ : TestField G.odd (h+r) (t+s) σ J)
  (z : Fin (n+1) → JetWord ι (h+r)) (hd : D.Nonempty) (hp : B ≠ Finset.univ)
  {L : Λ} (hL : 0 < L) (hw : Profile (degree G.odd ∘ z) u (width D h t r s))
  (hr : SuperCommutes u c) (hh : ∀ a, Commute ℏ a)

include hp hL hw hr hh

/-- The term in which the vertices in `B` come together, for one joined matching and with the sign
`faceSign` of the graph, is `survivingTerm`. -/
theorem signed_joined (i : Inside (JetWord.owner z) B) (j : Next B i.val)
    (hi : firstActive B i) (hj : (graph j).Connected ∧ 0 < (unused j).card) :
    faceSign D h t r s • Series.eval (Oriented.atCut B hc L)
      (term D hd G ψ ℏ z u c (joined B i j)) =
      survivingTerm D B hc ψ (JetWord.labels z) (oddPlaces G.odd (JetWord.labels z))
        (G.fields.coeff (JetWord.labels z)) u c ℏ (tensorJets (jets z)) L i j := by
  have ha := (active_joined B i j).mpr ⟨hi,hj.1⟩
  have hk : 0 < (unused (joined B i j)).card := by rw [← final_count B i j]; exact hj.2
  rw [term,dite_eq_left ⟨ha.1,hk⟩,map_smul,
    cut_joined ψ D hd B hc hp hL i j _ _ _ hi.1 ha hk,survivingTerm]
  by_cases ht : Graph.Defect.tau D (graph (joined B i j)) B h t r s = 0
  · have he := joined_factor D B i j (oddPlaces G.odd (JetWord.labels z)) (G.fields.coeff (JetWord.labels z)) u c ℏ
      (monotone_owner z) (by rw [count_owner]; exact hw) hr (G.fields.pair_parity _)
      (by omega) ht hh hi hj.1
    rw [count_owner] at he
    rw [PairingData.matchWeight,count_owner,smul_comm (wickFactor _ _ _),
      smul_smul,smul_smul,← TensorProduct.tmul_smul,
      ← TensorProduct.tmul_smul]
    congr 1
  · rw [first_zero D B i j hc _ ht]
    simp [arrange]

/-- **The term of the set `B`** for the words `z`, with the sign `faceSign` of the graph, is the sum
over the pairs of matchings with the coefficients of the two steps. -/
theorem signed_nested :
    faceSign D h t r s • Oriented.nestedCut hc L D hd G ψ ℏ z u c B =
      survivingBlock (w := JetWord.owner z) D B hc ψ (JetWord.labels z)
        (oddPlaces G.odd (JetWord.labels z)) (G.fields.coeff (JetWord.labels z))
        u c ℏ (tensorJets (jets z)) L := by
  rw [Oriented.nestedCut,survivingBlock,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rename_i hj
      exact signed_joined D B hc u c ℏ G ψ z hd hp hL hw hr hh i j hi hj
    · rw [smul_zero]
  · rw [smul_zero]

end HTProof.Pairing.Marked
end

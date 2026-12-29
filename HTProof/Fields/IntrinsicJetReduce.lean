module

public import HTProof.Fields.IntrinsicStencil
public import HTProof.Fields.DefectReduce

/-!
# The contraction of the pairs of a graph, on derivatives of the letters

Layer F, for statement D8 of `SPEC.md`, section 7. Let `G` be a graph with the set `D` of vertices
on the defect and the set `E` of defect edges. `symbol D G E t hc q` is its weight, a polynomial in
the momenta of the vertices, for the holomorphic derivatives `q` in the shifts of the edges
(`IntrinsicStencil.lean`).

* `reduce` is a linear map on the polynomials in the derivatives of the edges and of the remaining
  letters. It replaces the derivatives `q` of the edges by the weight for `q`, with given
  polynomials `v` in place of the momenta.
* `insert` is the contraction of the pairs. The derivatives of the two letters of a pair become
  derivatives of the edge, with a minus sign for the second letter. Then `reduce` is applied, where
  the momentum of a vertex is the sum of the derivatives of the remaining letters at this vertex.
* `reduce_word`, `insert_word`: the values on a word of derivatives of the edges times a polynomial
  in the derivatives of the remaining letters.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

variable {ι : Type} {N : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (v : Fin n × Fin (h+r) → Jets ι (h+r)) (hc : 0 < r+s)

/-- **The contraction of the edges.** A monomial in the derivatives of the edges and of the
remaining letters is mapped to its part for the letters times the weight of `G` for its part for the
edges. In the weight the momentum `i` is replaced by the polynomial `v i`. -/
def reduce (t : ℕ) (hc : 0 < r+s) : EdgeJets m ι (h+r) →ₗ[ℂ] Jets ι (h+r) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    let w := (Finsupp.toMultiset d).toList
    variablesOf (w.filterMap freePart) * aeval v (symbol D G E t hc (w.filterMap edgePart))

/-- The value of `reduce` on the product of a list of derivatives. -/
theorem reduce_list (w : List ((Fin m ⊕ ι) × Fin (h+r))) :
    reduce D G E v t hc (variablesOf w) =
      variablesOf (w.filterMap freePart) * aeval v (symbol D G E t hc (w.filterMap edgePart)) := by
  obtain ⟨d,hd,hp⟩ := variablesOf_monomial w
  have he : reduce D G E v t hc (monomial d 1) =
      variablesOf ((Finsupp.toMultiset d).toList.filterMap freePart) *
        aeval v (symbol D G E t hc ((Finsupp.toMultiset d).toList.filterMap edgePart)) :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [hd,he,symbol_perm D G E hc (hp.filterMap edgePart),variablesOf,variablesOf,
    ((hp.filterMap freePart).map _).prod_eq]

/-- The value of `reduce` on the derivatives `q` of the edges times a polynomial `P` in the
derivatives of the remaining letters: `P` times the weight for `q`. -/
theorem reduce_word (q : List (Fin m × Fin (h+r))) (P : Jets ι (h+r)) :
    reduce D G E v t hc (wordJet q.get P) =
      P * aeval v (symbol D G E t hc q) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => unfold wordJet at *; rw [map_add,add_mul,map_add,hp,hq,add_mul]
  | monomial d c =>
    have hs : wordJet q.get (monomial d c : Jets ι (h+r)) =
        c • wordJet q.get (monomial d 1 : Jets ι (h+r)) := by
      rw [wordJet,wordJet,show monomial d c = c • monomial d (1 : ℂ) by
        rw [← map_smul,smul_eq_mul,mul_one],map_smul,smul_mul_assoc]
    rw [hs,map_smul,show monomial d c = c • monomial d (1 : ℂ) by
      rw [← map_smul,smul_eq_mul,mul_one],smul_mul_assoc,← variablesOf_list]
    let l := (Finsupp.toMultiset d).toList
    let f := fun i : ι × Fin (h+r) => (Sum.inr (α := Fin m) i.1,i.2)
    let g := fun i : Fin m × Fin (h+r) => (Sum.inl (β := ι) i.1,i.2)
    have he : wordJet q.get (variablesOf l) = variablesOf (l.map f ++ q.map g) := by
      rw [wordJet,variablesOf,variablesOf,List.map_append,List.prod_append,map_list_prod,
        List.map_map,List.map_map,List.map_map]
      conv_rhs => rhs; rw [← List.ofFn_get q,List.map_ofFn,List.prod_ofFn]
      simp only [Function.comp_def,rename_X]
      rfl
    have hf (w : List (ι × Fin (h+r))) :
        (w.map f).filterMap freePart = w ∧ (w.map f).filterMap edgePart = [] := by
      induction w <;> simp_all only [List.map_nil,List.map_cons,List.filterMap_cons,
        List.filterMap_nil,f,edgePart,freePart,Sum.getLeft?,Sum.getRight?,Option.map,and_self]
    have hg (w : List (Fin m × Fin (h+r))) :
        (w.map g).filterMap freePart = [] ∧ (w.map g).filterMap edgePart = w := by
      induction w <;> simp_all only [List.map_nil,List.map_cons,List.filterMap_cons,
        List.filterMap_nil,g,edgePart,freePart,Sum.getLeft?,Sum.getRight?,Option.map,and_self]
    rw [he,reduce_list,List.filterMap_append,List.filterMap_append,(hf l).1,(hf l).2,
      (hg q).1,(hg q).2,List.append_nil,List.nil_append]

variable [Fintype ι] (u : Fin n ↪ Fin N) (ρ : ι → Fin N)

/-- **The contraction of the pairs of letters** of the graph `G`: a map from the polynomials in the
derivatives of all letters to the polynomials in the derivatives of the remaining letters `ι`. The
vertices of `G` are embedded by `u` into a larger set of vertices, and `ρ` gives the vertices of the
remaining letters. -/
def insert (t : ℕ) (hc : 0 < r+s) : Jets (Letter m ι) (h+r) →ₗ[ℂ] Jets ι (h+r) :=
  (reduce D G E (fun i => jetAt ρ (u i.1) i.2) t hc).comp (differences m ι _).toLinearMap

/-- The value of `insert` on derivatives `q` of the first letters of the pairs times a polynomial
`P` in the derivatives of the remaining letters. -/
theorem insert_word (q : List (Fin m × Fin (h+r))) (P : Jets ι (h+r)) :
    insert D G E u ρ t hc (withEdges q P) =
      P * aeval (fun i => jetAt ρ (u i.1) i.2) (symbol D G E t hc q) := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply,differences_edges,reduce_word]

end HTProof.Pairing.Defect.Intrinsic.Transfer
end

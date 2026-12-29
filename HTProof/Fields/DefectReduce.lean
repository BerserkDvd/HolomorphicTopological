module

public import HTProof.Fields.DefectStencil
public import HTProof.Fields.EdgeJets

/-!
# The contraction of the letters at the edges of an induced graph

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). An induced graph, in the bulk or
with vertices on the defect, acts on a polynomial in the derivatives of letters. Some of the letters
are the ends of its edges, and the others are free. The first ones are contracted: the derivatives
in the shifts of the edges are replaced by the momentum polynomial `symbol` of the graph, in which
the momentum of a vertex is a given polynomial in the derivatives of the free letters.

* `reduce` is this linear map on polynomials in the derivatives in the shifts and of the free
  letters, and `reduce_word` is its value on a product.
* `insert` starts from the derivatives of the letters at both ends of the edges. A derivative of the
  source is one in the shift, and a derivative of the target is minus this one. The momentum of a
  vertex is the sum of the derivatives of the free letters at this vertex. Letters at the other
  vertices are not changed.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {n m k h t r s : ℕ}

variable {ι : Type} {H N : ℕ}

/-- The variable of a derivative in the shift of an edge, or nothing for a derivative of a free
letter. -/
def edgePart (i : (Fin m ⊕ ι) × Fin H) : Option (Fin m × Fin H) :=
  i.1.getLeft?.map fun e => (e,i.2)

/-- The variable of a derivative of a free letter, or nothing for a derivative in the shift of an
edge. -/
def freePart (i : (Fin m ⊕ ι) × Fin H) : Option (ι × Fin H) :=
  i.1.getRight?.map fun j => (j,i.2)

variable (D : Finset (Fin n)) (G : Graph n m)
  (v : Fin n × Fin (h+r) → Jets ι (h+r)) (hc : 0 < r+s)

/-- **The contraction of the edges of the graph `G`**: a product of derivatives in the shifts and
derivatives of the free letters is mapped to the product of the latter with the momentum polynomial
`symbol` of the graph for the former. The polynomial `v` is put in for the momenta of the
vertices. -/
def reduce (t : ℕ) (hc : 0 < r+s) : EdgeJets m ι (h+r) →ₗ[ℂ] Jets ι (h+r) :=
  (basisMonomials _ ℂ).constr ℂ fun d =>
    let w := (Finsupp.toMultiset d).toList
    variablesOf (w.filterMap freePart) * aeval v (symbol D G t hc (w.filterMap edgePart))

/-- The value of `reduce` on a monomial can be computed from a list `w` of its variables in any
order. -/
theorem reduce_list (w : List ((Fin m ⊕ ι) × Fin (h+r))) :
    reduce D G v t hc (variablesOf w) =
      variablesOf (w.filterMap freePart) * aeval v (symbol D G t hc (w.filterMap edgePart)) := by
  obtain ⟨d,hd,hp⟩ := variablesOf_monomial w
  have he : reduce D G v t hc (monomial d 1) =
      variablesOf ((Finsupp.toMultiset d).toList.filterMap freePart) *
        aeval v (symbol D G t hc ((Finsupp.toMultiset d).toList.filterMap edgePart)) :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [hd,he,symbol_perm D G hc (hp.filterMap edgePart),variablesOf,variablesOf,
    ((hp.filterMap freePart).map _).prod_eq]

/-- The value of `reduce` on the product of a polynomial `P` in the derivatives of the free letters
with the derivatives `q` in the shifts is the product of `P` with the momentum polynomial `symbol`
for `q`, in which `v` is put in for the momenta of the vertices. -/
theorem reduce_word (q : List (Fin m × Fin (h+r))) (P : Jets ι (h+r)) :
    reduce D G v t hc (wordJet q.get P) =
      P * aeval v (symbol D G t hc q) := by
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

/-- The derivatives of the letters at the sources of the edges become derivatives in the shifts. -/
theorem differences_edges (q : List (Fin m × Fin H)) (P : Jets ι H) :
    differences m ι H (withEdges q P) = wordJet q.get P := by
  let e := fun i : ι × Fin H => ((Sum.inr (Sum.inr i.1) : Letter m ι),i.2)
  have he : (differences m ι H).comp (rename e) =
      rename (fun i : ι × Fin H => (Sum.inr i.1,i.2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [differences,e]
  rw [withEdges,wordJet,map_mul,map_prod,← AlgHom.comp_apply,he]
  simp [differences]

variable [Fintype ι] (u : Fin n ↪ Fin N) (ρ : ι → Fin N)

/-- **The contraction of the edges of the graph `G`** on polynomials in the derivatives of the
letters at the ends of its edges and of the free letters. The vertices of `G` are the vertices `u i`
of a larger graph, and the free letter `j` is at the vertex `ρ j`. -/
def insert (t : ℕ) (hc : 0 < r+s) : Jets (Letter m ι) (h+r) →ₗ[ℂ] Jets ι (h+r) :=
  (reduce D G (fun i => jetAt ρ (u i.1) i.2) t hc).comp (differences m ι _).toLinearMap

/-- The value of `insert` on the product of a polynomial `P` in the derivatives of the free letters
with derivatives `q` of the letters at the sources of the edges is the product of `P` with the
momentum polynomial `symbol` for `q`, in which the momentum of a vertex is the sum of the
derivatives of the free letters at this vertex. -/
theorem insert_word (q : List (Fin m × Fin (h+r))) (P : Jets ι (h+r)) :
    insert D G u ρ t hc (withEdges q P) =
      P * aeval (fun i => jetAt ρ (u i.1) i.2) (symbol D G t hc q) := by
  rw [insert,LinearMap.comp_apply,AlgHom.toLinearMap_apply,differences_edges,reduce_word]

end HTProof.Pairing.Marked
end

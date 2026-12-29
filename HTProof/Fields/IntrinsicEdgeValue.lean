module

public import HTProof.Universal.IntrinsicGraphValue
public import HTProof.Fields.DefectEdgeValue

/-!
# The integral of a graph as a function of the derivatives

Layer F, for statement D8 of `SPEC.md`, section 7. Let `a` be a test form in the positions of `k`
letters. The letter `i` is at the vertex `ρ i` of a graph `G`, with the set `D` of vertices on the
defect and the set `E` of defect edges. `edgeValue D G E ρ a L` is the linear functional on the
polynomials in the derivatives of the edges and of the letters whose value on a monomial is the
integral of the graph at the scale `L` with these derivatives. The derivatives act on `a` before the
positions of the letters at the same vertex are identified.

* `edgeValue_symbol`: the value on a product of derivatives in any order.
* `edgeValue_positions`, `edgeValue_resolve`: a derivative at a vertex is the sum of the derivatives
  of the letters at this vertex (`positionVar`).
* `contracted_resolve`: a polynomial `P` which is inserted into the integral of the contracted graph
  acts by derivatives of the letters and of the edges.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Transfer
open MvPolynomial Graph Graph.Defect TensorProduct Marked
open scoped Classical
variable {n m k h t r s : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (ρ : Fin k → Fin n)
  (a : TestForm k (h+r) (t+s)) (L : ℝ)

/-- **The integral of the graph `G` at the scale `L`** as a linear functional on the polynomials in
the derivatives of the edges and of the `k` letters, for the test form `a` in the positions of the
letters. -/
def edgeValue : Module.Dual ℂ (EdgeJets m (Fin k) (h+r)) :=
  (basisMonomials _ ℂ).constr ℂ fun p =>
    Graph.Defect.Intrinsic.graphValue D G E (shiftWord p).get (partialJet ρ (freeWord p) a) L

/-- The value on a monomial is the integral of the graph with these derivatives. -/
theorem edgeValue_monomial (p : Powers m k (h+r)) :
    edgeValue D G E ρ a L (monomial p 1) =
      Graph.Defect.Intrinsic.graphValue D G E (shiftWord p).get (partialJet ρ (freeWord p) a) L :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ p

/-- The value on the product of the derivatives `q` of the edges and `l` of the letters. -/
theorem edgeValue_symbol (ha : IsTestData a)
    (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    edgeValue D G E ρ a L (Pairing.edgeSymbol q l) = Graph.Defect.Intrinsic.graphValue D G E q.get (partialJet ρ l a) L := by
  obtain ⟨p,hp,hq,hl⟩ := edgeSymbol_powers q l
  rw [hp,edgeValue_monomial,partialJet_perm ha hl,Graph.Defect.Intrinsic.graphValue_perm D G E _ hq]

variable {N : ℕ} (v : Fin k → Fin N) (π : Fin N → Fin n) {a : TestForm k (h+r) (t+s)}
  {L : ℝ} (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty) (had : E ⊆ G.edgeSet D) (hdim : 0 < h+t) (hc : 0 < r+s)
  (ha : IsTestData a) (hL : 0 < L)

include hg hm hd had hdim hc ha hL in
/-- The letters are at the vertices `v`, and the map `π` identifies some of these vertices. The
derivatives `w` at the vertices before the identification are sums of derivatives of the letters. -/
theorem edgeValue_positions (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))
    (w : List (Fin N × Fin (h+r))) :
    edgeValue D G E (π ∘ v) a L (Pairing.edgeSymbol q l * (w.map (positionVar v m)).prod) =
      Graph.Defect.Intrinsic.graphValue D G E q.get (partialJet π w (partialJet v l a)) L := by
  induction w generalizing l with
  | nil =>
    rw [List.map_nil,List.prod_nil,mul_one,edgeValue_symbol _ _ _ _ _ _ ha,partialJet_twice]
  | cons i w ih =>
    rw [partialJet_chain ha,Graph.Defect.Intrinsic.graphValue_sum D G E _ _
      (fun j => (ha.partialJet v (l ++ [(j,i.2)])).partialJet _ _) hg hm hd had hdim hc q.get hL,
      List.map_cons,List.prod_cons,positionVar,← Finset.sum_filter,Finset.sum_mul,
      Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : Pairing.edgeSymbol q (l ++ [(j,i.2)]) = Pairing.edgeSymbol q l * freeVar m (j,i.2) := by
      simp only [Pairing.edgeSymbol,List.map_append,List.prod_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      ring
    rw [← ih,he,mul_assoc]

include hg hm hd had hdim hc ha hL in
/-- The same for a list `w` of derivatives at the vertices and in the shifts of the edges. -/
theorem edgeValue_resolve (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))
    (w : List ((Fin N × Fin (h+r)) ⊕ (Fin m × Fin (h+r)))) :
    edgeValue D G E (π ∘ v) a L (Pairing.edgeSymbol q l *
        aeval (Sum.elim (positionVar v m) (shiftVar k)) (variablesOf w)) =
      Graph.Defect.Intrinsic.graphValue D G E (q ++ w.filterMap Sum.getRight?).get
        (partialJet π (w.filterMap Sum.getLeft?) (partialJet v l a)) L := by
  rw [resolve_word,← edgeValue_positions D G E v π hg hm hd had hdim hc ha hL]
  congr 1
  simp only [Pairing.edgeSymbol,List.map_append,List.prod_append]
  ring

variable {L : ℝ}

/-- **A polynomial `P` which is inserted into the integral of the contracted graph.** `P` is a
polynomial in the derivatives at the vertices of `G` and in the shifts of the edges outside `C`. A
derivative at a vertex acts as the sum of the derivatives of the letters at this vertex. -/
theorem contracted_resolve (C : Finset (Fin n)) (hg : G.Connected) (hd : D.Nonempty)
    (had : E ⊆ G.edgeSet D) (hdim : 0 < h+t) (hc : 0 < r+s) (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a)
    (hL : 0 < L) (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    Graph.Defect.Intrinsic.contracted D G E C q.get (partialJet ρ l a) L P =
      edgeValue (outerMarks D C) (G.contract C) (Graph.Defect.Intrinsic.outerSpecies G E C) (Graph.collapse C ∘ ρ) a L
        (Pairing.edgeSymbol (G.outerWord C q.get) l *
          aeval (Sum.elim (positionVar ρ _) (shiftVar k)) P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,mul_add,map_add,hP,hQ]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,mul_smul_comm,map_smul]
    congr 1
    conv_rhs => rw [← variablesOf_list]
    rw [
      edgeValue_resolve _ _ _ _ _ (G.connected_contract C hg hn) (outer_positive G C hg hn hp)
        (outer_marked C hd) (Graph.Defect.Intrinsic.outer_allowed had) hdim hc ha hL]
    rw [← variablesOf_list,Graph.Defect.Intrinsic.contracted_word D G E C q.get _ hg hd had hdim hc hn hp
      (ha.partialJet ρ l) hL]
    rfl

end HTProof.Pairing.Defect.Intrinsic.Transfer
end

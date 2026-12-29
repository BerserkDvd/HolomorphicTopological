module

public import HTProof.Fields.DefectContractions
public import HTProof.Fields.InsertionAction

/-!
# Graph integrals as functions of the derivatives in the shifts and of the letters

Layer F, for statement F1 of `SPEC.md` with a defect (section 7). Take a graph with the vertices `D`
on the defect, and letters at its vertices. Its integral is a linear function `edgeValue` of a
polynomial in the derivatives in the shifts of the edges and in the derivatives of the letters. The
scale `L` is a real number, for the integral over the times up to `L`, or of the type
`Graph.Defect.Upper`, for the upper faces (class `Graph.Defect.Weights`).

* `edgeValue_positions`: a derivative in the position of a vertex is the sum of the derivatives of
  the letters at this vertex.
* `contracted_resolve`: the integral of a contracted graph, on which a polynomial in the derivatives
  of the positions and of the shifts acts, is the value of `edgeValue` for the contracted graph,
  with this substitution.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect TensorProduct
open scoped Classical
variable {Λ : Type} [LT Λ] [OfNat Λ 0] [Graph.Defect.Weights Λ]
variable {n m k h t r s : ℕ}

variable (D : Finset (Fin n)) (G : Graph n m) (ρ : Fin k → Fin n)
  (a : TestForm k (h+r) (t+s)) (L : Λ)

/-- **The integral of the graph `G`** with the letters of the test form `a`, as a linear function of
a polynomial in the derivatives in the shifts of the edges and of the letters. The letter `i` is at
the vertex `ρ i`, and the vertices in `D` are on the defect. -/
def edgeValue : Module.Dual ℂ (EdgeJets m (Fin k) (h+r)) :=
  (basisMonomials _ ℂ).constr ℂ fun p =>
    graphIntegral D G (shiftWord p).get (partialJet ρ (freeWord p) a) L

/-- The value of `edgeValue` on a monomial is a graph integral. -/
theorem edgeValue_monomial (p : Powers m k (h+r)) :
    edgeValue D G ρ a L (monomial p 1) =
      graphIntegral D G (shiftWord p).get (partialJet ρ (freeWord p) a) L :=
  Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ p

/-- The value of `edgeValue` on the monomial with the derivatives `q` in the shifts and `l` of the
letters is the graph integral with these derivatives. The lists `q` and `l` can be in any order. -/
theorem edgeValue_symbol (ha : IsTestData a)
    (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r))) :
    edgeValue D G ρ a L (edgeSymbol q l) = graphIntegral D G q.get (partialJet ρ l a) L := by
  obtain ⟨p,hp,hq,hl⟩ := edgeSymbol_powers q l
  rw [hp,edgeValue_monomial,partialJet_perm ha hl,graphIntegral_perm D G _ hq]

variable {N : ℕ} (v : Fin k → Fin N) (π : Fin N → Fin n) {a : TestForm k (h+r) (t+s)}
  {L : Λ} (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty) (hc : 0 < r+s)
  (ha : IsTestData a) (hL : 0 < L)

include hg hm hd hc ha hL in
/-- Derivatives `w` in the positions of the vertices act as the sums of the derivatives of the
letters at these vertices, also before some of the vertices are identified by `π`. -/
theorem edgeValue_positions (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))
    (w : List (Fin N × Fin (h+r))) :
    edgeValue D G (π ∘ v) a L (edgeSymbol q l * (w.map (positionVar v m)).prod) =
      graphIntegral D G q.get (partialJet π w (partialJet v l a)) L := by
  induction w generalizing l with
  | nil =>
    rw [List.map_nil,List.prod_nil,mul_one,edgeValue_symbol _ _ _ _ _ ha,partialJet_twice]
  | cons i w ih =>
    rw [partialJet_chain ha,graphIntegral_sum D G _ _
      (fun j => (ha.partialJet v (l ++ [(j,i.2)])).partialJet _ _) hg hm hd hc q.get hL,
      List.map_cons,List.prod_cons,positionVar,← Finset.sum_filter,Finset.sum_mul,
      Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : edgeSymbol q (l ++ [(j,i.2)]) = edgeSymbol q l * freeVar m (j,i.2) := by
      simp only [edgeSymbol,List.map_append,List.prod_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      ring
    rw [← ih,he,mul_assoc]

/-- The substitution for a word of derivatives in the positions and in the shifts is the product of
the two substitutions. -/
theorem resolve_word (w : List ((Fin N × Fin (h+r)) ⊕ (Fin m × Fin (h+r)))) :
    aeval (Sum.elim (positionVar v m) (shiftVar k)) (variablesOf w) =
      ((w.filterMap Sum.getLeft?).map (positionVar v m)).prod *
      ((w.filterMap Sum.getRight?).map (shiftVar k)).prod := by
  induction w with
  | nil => simp [variablesOf]
  | cons i w ih =>
    rw [show variablesOf (i::w) = X i * variablesOf w by simp [variablesOf],map_mul,aeval_X,ih]
    cases i <;> simp [List.filterMap_cons,Sum.getLeft?,Sum.getRight?] <;> ring

include hg hm hd hc ha hL in
/-- Let `w` be a word of derivatives in the positions of the vertices and in the shifts of the
edges. The value of `edgeValue` on a product with the substitution of `resolve_word` for `w` is the
graph integral with these derivatives. -/
theorem edgeValue_resolve (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))
    (w : List ((Fin N × Fin (h+r)) ⊕ (Fin m × Fin (h+r)))) :
    edgeValue D G (π ∘ v) a L (edgeSymbol q l *
        aeval (Sum.elim (positionVar v m) (shiftVar k)) (variablesOf w)) =
      graphIntegral D G (q ++ w.filterMap Sum.getRight?).get
        (partialJet π (w.filterMap Sum.getLeft?) (partialJet v l a)) L := by
  rw [resolve_word,← edgeValue_positions D G v π hg hm hd hc ha hL]
  congr 1
  simp only [edgeSymbol,List.map_append,List.prod_append]
  ring

variable {L : Λ}

/-- **The integral of the contracted graph**, on which the polynomial `P` in the derivatives in the
positions and in the shifts acts, is a value of `edgeValue` for the contracted graph. In `P` the
derivative in the position of a vertex is replaced by the sum of the derivatives of the letters at
this vertex. -/
theorem contracted_resolve (C : Finset (Fin n)) (hg : G.Connected) (hd : D.Nonempty)
    (hc : 0 < r+s) (hn : C.Nonempty) (hp : C ≠ Finset.univ) (ha : IsTestData a)
    (hL : 0 < L) (q : List (Fin m × Fin (h+r))) (l : List (Fin k × Fin (h+r)))
    (P : MvPolynomial (G.InsertionVar C (h+r)) ℂ) :
    Pairing.Defect.Oriented.contractAt D G C q.get (partialJet ρ l a) L P =
      edgeValue (outerMarks D C) (G.contract C) (collapse C ∘ ρ) a L
        (edgeSymbol (G.outerWord C q.get) l *
          aeval (Sum.elim (positionVar ρ _) (shiftVar k)) P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,mul_add,map_add,hP,hQ]
  | monomial d c =>
    rw [show monomial d c = c • monomial d (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one],
      map_smul,map_smul,mul_smul_comm,map_smul]
    congr 1
    conv_rhs => rw [← variablesOf_list]
    rw [
      edgeValue_resolve _ _ _ _ (G.connected_contract C hg hn) (outer_positive G C hg hn hp)
        (outer_marked C hd) hc ha hL]
    rw [Pairing.Defect.Oriented.contractAt,graphIntegral]
    split
    · exact Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
    · rw [← variablesOf_list,contracted_word D G C q.get _ hg hd hc hn hp
        (ha.partialJet ρ l) (Weights.pos hL)]
      rfl

end HTProof.Pairing.Marked
end

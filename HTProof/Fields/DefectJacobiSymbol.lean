module

public import HTProof.Fields.DefectEdgeValue
public import HTProof.Fields.DefectReduce

/-!
# Inserting a momentum polynomial into the one of the contracted graph

Layer F, for statement U7 of `SPEC.md`, for the graphs of section 7. In a term of the quadratic
identity a set `B` of vertices of a graph `A` is contracted. The momentum polynomial of the induced
graph on `B` acts on the momentum polynomial of the contracted graph: the momentum of a vertex in
`B` acts as this momentum plus the derivatives, with signs, in the shifts of the edges which leave
`B`.

* `compose` is this action for any polynomial in the derivatives in the positions of the vertices
  and in the shifts of the edges outside `B`. In the momentum polynomial of the contracted graph the
  momentum of the new vertex is the sum of the momenta of the vertices in `B` (`compose_word`).
* `compose_limit`: the sum over the upper faces of the contracted graph, on which such a polynomial
  acts, tends for `L → 0` to the action of `compose` on the test form, up to the normalization of
  the volume.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Marked
open MvPolynomial Graph Graph.Defect Operator TensorProduct Filter Topology
open scoped Classical
variable {n m k h t r s : ℕ} (D : Finset (Fin n)) (A : Graph n m)
  (B : Finset (Fin n)) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r))

/-- **The momentum polynomial of the graph `A` with `B` contracted, on which a polynomial `P`
acts.** The variables of `P` are the derivatives in the positions of the vertices of `A` and in the
shifts of the edges outside `B`. The result is a polynomial in the momenta of the vertices of `A`.
Of the derivatives `q` in the shifts of the edges of `A` those for edges outside `B` are
included. -/
def compose (t : ℕ) (hc : 0 < r+s) (q : Fin k → Fin m × Fin (h+r)) :
    MvPolynomial (A.InsertionVar B (h+r)) ℂ →ₗ[ℂ] Jets (Fin n) (h+r) :=
  (reduce (outerMarks D B) (A.contract B)
    (fun i => jetAt (collapse B) i.1 i.2) t hc).comp
    ((LinearMap.mulLeft ℂ (edgeSymbol (A.outerWord B q) [])).comp
      (aeval (Sum.elim (positionVar (id : Fin n → Fin n) _) (shiftVar n))).toLinearMap)

/-- The value of `compose` on a monomial. The derivatives in the positions are factors of the
result, and the derivatives in the shifts are taken in the momentum polynomial of the contracted
graph. -/
theorem compose_word (w : List (A.InsertionVar B (h+r))) :
    compose D A B t hc q (variablesOf w) =
      variablesOf (w.filterMap Sum.getLeft?) *
        Pairing.Defect.substitute (collapse B) _
          (symbol (outerMarks D B) (A.contract B) t hc
            (A.outerWord B q ++ w.filterMap Sum.getRight?)) := by
  have he : positionVar (id : Fin n → Fin n) (A.edgeSet B)ᶜ.card (H := h+r) =
      freeVar (A.edgeSet B)ᶜ.card := by
    funext i
    simp [positionVar]
  rw [compose,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply,resolve_word,he]
  have hu : edgeSymbol (A.outerWord B q) ([] : List (Fin n × Fin (h+r))) *
      (((w.filterMap Sum.getLeft?).map (freeVar (A.edgeSet B)ᶜ.card)).prod *
        ((w.filterMap Sum.getRight?).map (shiftVar n)).prod) =
      edgeSymbol (A.outerWord B q ++ w.filterMap Sum.getRight?) (w.filterMap Sum.getLeft?) := by
    simp only [edgeSymbol,List.map_append,List.map_nil,List.prod_nil,one_mul,List.prod_append]
    ring
  rw [hu,edgeSymbol_eq,reduce_word]
  rfl

/-- The sum over the upper faces of a connected graph with a vertex on the defect tends for `L → 0`
to the action of its momentum polynomial on the test form, up to the normalization of the volume. -/
theorem surface_symbol (hg : A.Connected) (hd : D.Nonempty) (hm : 0 < m)
    (a : Probe n h t r s) (u : List (Fin m × Fin (h+r))) :
    Tendsto (surface D A u.get a.a) (𝓝[>] 0)
      (𝓝 (vertexFactor h * Graph.Defect.action a (symbol D A t hc u))) := by
  cases m with
  | zero => omega
  | succ m =>
    let d : Diagram h t r s := ⟨n,m,u.length,D,hd,A,hg,a.a,a.test,u.get⟩
    rw [symbol,dite_eq_left hg,dite_eq_left hd,map_smul,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (vertexFactor_ne h),one_mul]
    have hl := surface_limit d hc
    rw [d.collision_polynomial hc] at hl
    exact hl

/-- **The sum over the upper faces of the contracted graph**, on which the polynomial `P` acts,
tends for `L → 0` to the action of `compose D A B t hc q P` on the test form, up to the
normalization of the volume. -/
theorem compose_limit (hg : A.Connected) (hd : D.Nonempty)
    (hn : B.Nonempty) (hp : B ≠ Finset.univ) (a : Probe n h t r s)
    (P : MvPolynomial (A.InsertionVar B (h+r)) ℂ) :
    Tendsto (fun L => Rim.contracted D A B q a.a L P) (𝓝[>] 0)
      (𝓝 (vertexFactor h * Graph.Defect.action a (compose D A B t hc q P))) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add,mul_add]
    exact hP.add hQ
  | monomial b c =>
    let w := (Finsupp.toMultiset b).toList
    have he (L : ℝ) : Rim.contracted D A B q a.a L (monomial b 1) =
        Rim.outerValue D A B q a.a L w := Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ b
    have hv := surface_symbol (outerMarks D B) (A.contract B) hc
      (A.connected_contract B hg hn) (outer_marked B hd) (outer_positive A B hg hn hp)
      (⟨_,a.test.partialJet (collapse B) (w.filterMap Sum.getLeft?)⟩ : Probe _ h t r s)
      (A.outerWord B q ++ w.filterMap Sum.getRight?)
    rw [Pairing.Defect.action_substitute] at hv
    rw [show monomial b c = c • monomial b (1 : ℂ) by rw [← map_smul,smul_eq_mul,mul_one]]
    simp only [map_smul,he,smul_eq_mul]
    rw [← variablesOf_list,compose_word,mul_left_comm]
    exact hv.const_mul _

end HTProof.Pairing.Marked
end

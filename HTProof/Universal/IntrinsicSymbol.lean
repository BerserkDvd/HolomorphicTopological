module

public import HTProof.Universal.GraphPositionSymbol
public import HTProof.Universal.IntrinsicCurrent

/-!
# Derivatives in the positions as multiplication by polynomials

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7).

Fix positive Schwinger times, and consider polynomials in two kinds of variables (`EdgeVar`): one
for each holomorphic derivative of the test form in the position of a vertex, and one for each
derivative in the shift of an edge. The linear functional `edgeDual` assigns to a monomial the value
at the positions `x` of the function `pieceTest`, a linear functional of the test form times the
propagators, with these derivatives.

The derivative of this value in a holomorphic coordinate `i` of a vertex is the value for the
polynomial multiplied by `Graph.vertexSymbol` (`vertexSymbol_deriv`). This is the variable of `i`
plus the sum over the edges at the vertex, with the sign of their direction, of the variables of
their shifts. In this way the momentum `λ_v` in statement U8(d) acts on the test form and, by `∂_v`,
on the shifts. The positions of the vertices need not coincide here.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Fin m → ℝ)

open MvPolynomial
variable (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s)) (x : Fin n → Space (h+r) (t+s))

/-- The value at the positions `x` of the linear functional `L` on the test form times the
propagators, for a word `w` of derivatives of the test form in the positions and of derivatives in
the shifts. The word `q` contains further derivatives in the shifts. -/
def edgeWordAt (w : List (EdgeVar n m (h+r))) :=
  pieceTest G E τ L (q ++ w.filterMap Sum.getRight?)
    (partialJet id (w.filterMap Sum.getLeft?) a) x

/-- The linear functional on the polynomials in the derivatives whose values on monomials are given
by `edgeWordAt`. -/
def edgeDual : Module.Dual ℂ (MvPolynomial (EdgeVar n m (h+r)) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d => edgeWordAt G E τ L q a x (Finsupp.toMultiset d).toList

variable {a} (ha : IsTestData a)

include ha in
/-- The value of `edgeDual` on the product of the variables of a word is `edgeWordAt` for this word,
in any order. -/
theorem edgeDual_variables (w : List (EdgeVar n m (h+r))) :
    edgeDual G E τ L q a x (variablesOf w) = edgeWordAt G E τ L q a x w := by
  obtain ⟨d,hd,hp⟩ := variablesOf_monomial w
  let l := (Finsupp.toMultiset d).toList
  have he : partialJet id (l.filterMap Sum.getLeft?) a =
      partialJet id (w.filterMap Sum.getLeft?) a := by
    funext y
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [positionWord_perm (show BoundedDerivs (Form.coeff I a) from ⟨ha.1 I,ha.2.1 I⟩)
      (hp.filterMap Sum.getLeft?)]
  have hh := (hp.filterMap Sum.getRight?).append_left q
  have hd' : edgeDual G E τ L q a x (monomial d 1) = edgeWordAt G E τ L q a x l :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [hd,hd',edgeWordAt,edgeWordAt,he,pieceTest,pieceTest,zFactor_list,zFactor_list]
  exact congrArg (· * _) (hh.map _).prod_eq

include ha in
/-- The value of `edgeDual` on the product of the variables of a word and a further variable is
`edgeWordAt` for the word with this variable at the end. -/
theorem edgeDual_next (w : List (EdgeVar n m (h+r))) (i : EdgeVar n m (h+r)) :
    edgeDual G E τ L q a x (variablesOf w * MvPolynomial.X i) = edgeWordAt G E τ L q a x (w ++ [i]) := by
  rw [← edgeDual_variables G E τ L q x ha]
  simp [variablesOf]

variable (i : Fin n × Fin (h+r)) (ht : ∀ e, 0 < τ e)
include ha ht

/-- The derivative in a holomorphic coordinate of a vertex is the multiplication by
`Graph.vertexSymbol`, for a product of variables. -/
theorem vertexSymbol_word (w : List (EdgeVar n m (h+r))) :
    DifferentiableAt ℝ (fun y => edgeDual G E τ L q a y (variablesOf w)) x ∧
    wirt i.1 i.2 (fun y => edgeDual G E τ L q a y (variablesOf w)) x =
      edgeDual G E τ L q a x (variablesOf w * G.vertexSymbol i) := by
  simp only [vertexSymbol,mul_add,Finset.mul_sum,mul_smul_comm,map_add,map_sum,map_smul,
    smul_eq_mul,edgeDual_next G E τ L q _ ha,edgeDual_variables G E τ L q _ ha]
  simp only [edgeWordAt,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
    Sum.getLeft?,Sum.getRight?,List.append_nil,← List.append_assoc]
  exact ⟨(pieceTest_deriv G E τ L _ (ha.partialJet id _) i.1 i.2 x ht),
    pieceTest_word G E τ L _ ha i.1 i.2 x ht _⟩

/-- **The derivative in a holomorphic coordinate `i` of a vertex is the multiplication by
`Graph.vertexSymbol`**, for every polynomial `P` in the derivatives, at positive times. -/
theorem vertexSymbol_deriv (P : MvPolynomial (EdgeVar n m (h+r)) ℂ) :
    DifferentiableAt ℝ (fun y => edgeDual G E τ L q a y P) x ∧
    wirt i.1 i.2 (fun y => edgeDual G E τ L q a y P) x =
      edgeDual G E τ L q a x (P * G.vertexSymbol i) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have he : monomial d c = c • variablesOf (Finsupp.toMultiset d).toList := by
      rw [variablesOf_list,← map_smul,smul_eq_mul,mul_one]
    obtain ⟨hd,hv⟩ := vertexSymbol_word G E τ L q x ha i ht (Finsupp.toMultiset d).toList
    simp only [he,smul_mul_assoc,map_smul,smul_eq_mul]
    refine ⟨hd.const_mul _,?_⟩
    rw [wirt,fderiv_const_mul hd,← hv,wirt]
    simp only [smul_apply,smul_eq_mul]
    ring
  | add P Q hp hq =>
    simp only [add_mul,map_add]
    refine ⟨hp.1.add hq.1,?_⟩
    rw [← hp.2,← hq.2,wirt,fderiv_fun_add hp.1 hq.1,wirt,wirt]
    simp only [add_apply]
    ring

end HTProof.Graph.Defect.Intrinsic
end

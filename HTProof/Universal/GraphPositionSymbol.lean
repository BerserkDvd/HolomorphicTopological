module

public import HTProof.Universal.GraphPositionLeibniz
public import HTProof.Universal.GraphCollisionAction

/-!
# The full momentum substitution at positive times

Section 7, U8(d). Differentiate a product with any existing word of
position and shift derivatives. The result is multiplication by a
linear momentum polynomial, before restriction to the diagonal.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph
open Grassmann GraphDir
open scoped Classical
variable {n m H T : ℕ} (G : Graph n m) (τ : Fin m → ℝ)

open MvPolynomial
abbrev EdgeVar (n m H : ℕ) := (Fin n × Fin H) ⊕ (Fin m × Fin H)

variable (L : Module.Dual ℂ (Grassmann (GraphDir n m H T)))
  (q : List (Fin m × Fin H)) (a : TestForm n H T) (x : Fin n → Space H T)

def edgeWordAt (w : List (EdgeVar n m H)) :=
  G.edgeTest τ L (q ++ w.filterMap Sum.getRight?)
    (partialJet id (w.filterMap Sum.getLeft?) a) x

def edgeDual : Module.Dual ℂ (MvPolynomial (EdgeVar n m H) ℂ) :=
  (basisMonomials _ ℂ).constr ℂ fun d => G.edgeWordAt τ L q a x (Finsupp.toMultiset d).toList

def vertexSymbol (i : Fin n × Fin H) : MvPolynomial (EdgeVar n m H) ℂ :=
  X (Sum.inl i) + ∑ e, (G.lift.incidence e i.1 : ℂ) • X (Sum.inr (e,i.2))

variable {a} (ha : IsTestData a)

include ha in
theorem edgeDual_variables (w : List (EdgeVar n m H)) :
    G.edgeDual τ L q a x (variablesOf w) = G.edgeWordAt τ L q a x w := by
  obtain ⟨d,hd,hp⟩ := variablesOf_monomial w
  let l := (Finsupp.toMultiset d).toList
  have he : partialJet id (l.filterMap Sum.getLeft?) a =
      partialJet id (w.filterMap Sum.getLeft?) a := by
    funext y
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [positionWord_perm (show BoundedDerivs (Form.coeff I a) from ⟨ha.1 I,ha.2.1 I⟩)
      (hp.filterMap Sum.getLeft?)]
  have hh := (hp.filterMap Sum.getRight?).append_left q
  have hd' : G.edgeDual τ L q a x (monomial d 1) = G.edgeWordAt τ L q a x l :=
    Module.Basis.constr_basis (basisMonomials _ ℂ) ℂ _ d
  rw [hd,hd',edgeWordAt,edgeWordAt,he,edgeTest,edgeTest,zFactor_list,zFactor_list]
  exact congrArg (· * _) (hh.map _).prod_eq

include ha in
theorem edgeDual_next (w : List (EdgeVar n m H)) (i : EdgeVar n m H) :
    G.edgeDual τ L q a x (variablesOf w * X i) = G.edgeWordAt τ L q a x (w ++ [i]) := by
  rw [← edgeDual_variables G τ L q x ha]
  simp [variablesOf]

variable (i : Fin n × Fin H) (ht : ∀ e, 0 < τ e)
include ha ht

theorem vertexSymbol_word (w : List (EdgeVar n m H)) :
    DifferentiableAt ℝ (fun y => G.edgeDual τ L q a y (variablesOf w)) x ∧
    wirt i.1 i.2 (fun y => G.edgeDual τ L q a y (variablesOf w)) x =
      G.edgeDual τ L q a x (variablesOf w * G.vertexSymbol i) := by
  simp only [vertexSymbol,mul_add,Finset.mul_sum,mul_smul_comm,map_add,map_sum,map_smul,
    smul_eq_mul,edgeDual_next G τ L q _ ha,edgeDual_variables G τ L q _ ha]
  simp only [edgeWordAt,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
    Sum.getLeft?,Sum.getRight?,List.append_nil,← List.append_assoc]
  exact ⟨(G.edgeTest_deriv τ L _ (ha.partialJet id _) i.1 i.2 x ht).1,
    G.edgeTest_word τ L _ ha i.1 i.2 x ht _⟩

theorem vertexSymbol_deriv (P : MvPolynomial (EdgeVar n m H) ℂ) :
    DifferentiableAt ℝ (fun y => G.edgeDual τ L q a y P) x ∧
    wirt i.1 i.2 (fun y => G.edgeDual τ L q a y P) x =
      G.edgeDual τ L q a x (P * G.vertexSymbol i) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have he : monomial d c = c • variablesOf (Finsupp.toMultiset d).toList := by
      rw [variablesOf_list,← map_smul,smul_eq_mul,mul_one]
    obtain ⟨hd,hv⟩ := G.vertexSymbol_word τ L q x ha i ht (Finsupp.toMultiset d).toList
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

end HTProof.Graph
end

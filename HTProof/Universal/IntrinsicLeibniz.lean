module

public import HTProof.Universal.IntrinsicPosition

/-! # U4(b). The derivative at a vertex, with intrinsic edges and an arbitrary test form. -/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Times m)

variable (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))

def edgeTest (x : Fin n → Space (h+r) (t+s)) :=
  G.edgeWeight τ q x * L (posEmbed (a x) * (blocks G E h t r s).prod (x,τ))

theorem edgeTest_sum (x : Fin n → Space (h+r) (t+s)) :
    edgeTest G E τ L q a x = ∑ I, Form.coeff I a x * testedEdges G E τ q (withPosition L I) x := by
  rw [edgeTest]
  conv_lhs => rw [Form.eq_sum_coeff a x]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,smul_eq_mul,Finset.mul_sum,
    testedEdges,withPosition,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {a} (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (x : Fin n → Space (h+r) (t+s))
  (ht : ∀ e, 0 < τ e)

include ha ht in
theorem edgeTest_deriv :
    DifferentiableAt ℝ (edgeTest G E τ L q a) x ∧
    wirt v j (edgeTest G E τ L q a) x =
      edgeTest G E τ L q (partialJet id [(v,j)] a) x +
      ∑ e, (G.lift.incidence e v : ℂ) * edgeTest G E τ L ((e,j)::q) a x := by
  let f := fun I => Form.coeff I a
  let g := fun I => testedEdges G E τ q (withPosition L I)
  have hf (I) : DifferentiableAt ℝ (f I) x :=
    ((ha.1 I).differentiable (by simp)) _
  have hg (I) : DifferentiableAt ℝ (g I) x :=
    (testedEdges_deriv G E τ v j x q _ ht).1
  have hu : edgeTest G E τ L q a = fun y => ∑ I, f I y * g I y :=
    funext (edgeTest_sum G E τ L q a)
  rw [hu]
  refine ⟨DifferentiableAt.fun_sum (fun I _ => (hf I).mul (hg I)),?_⟩
  rw [wirt_eq,Frame.deriv_sum _ _ _ (fun I y => f I y * g I y)
    (fun I _ => (hf I).mul (hg I)),edgeTest_sum]
  simp only [Frame.deriv_mul _ _ (hf _) (hg _),← wirt_eq,f,g,incidence_edges G E _ _ _ _ _ _ ht,
    coeff_vertexJet ha,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  simp only [edgeTest_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _


end HTProof.Graph.Defect.Intrinsic
end

module

public import HTProof.Universal.GraphPositionCurrent

/-!
# The vertex derivative with an arbitrary odd functional

Section 7, U8(d). The derivative splits into the derivative of the
test and one shift derivative for each incident edge with its sign.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph
open Grassmann GraphDir
open scoped Classical
variable {n m H T : ℕ} (G : Graph n m) (τ : Fin m → ℝ)

variable (L : Module.Dual ℂ (Grassmann (GraphDir n m H T)))
  (q : List (Fin m × Fin H)) (a : TestForm n H T)

def edgeTest (x : Fin n → Space H T) :=
  G.lift.zFactor q.get (x,τ) * L (posEmbed (a x) * G.lift.anchoredForm 0 0 (x,τ))

def withPosition (I : Finset (PosDir n H T)) : Module.Dual ℂ (Grassmann (GraphDir n m H T)) :=
  L ∘ₗ LinearMap.mulLeft ℂ (posEmbed (monomial I))

theorem edgeTest_sum (x : Fin n → Space H T) :
    G.edgeTest τ L q a x = ∑ I, Form.coeff I a x * G.testedEdges τ q (withPosition L I) x := by
  rw [edgeTest]
  conv_lhs => rw [Form.eq_sum_coeff a x]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,smul_eq_mul,Finset.mul_sum,
    testedEdges,withPosition,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {a} (ha : IsTestData a) (v : Fin n) (j : Fin H) (x : Fin n → Space H T)
  (ht : ∀ e, 0 < τ e)

include ha ht in
theorem edgeTest_deriv :
    DifferentiableAt ℝ (G.edgeTest τ L q a) x ∧
    wirt v j (G.edgeTest τ L q a) x =
      G.edgeTest τ L q (partialJet id [(v,j)] a) x +
      ∑ e, (G.lift.incidence e v : ℂ) * G.edgeTest τ L ((e,j)::q) a x := by
  let f := fun I => Form.coeff I a
  let g := fun I => G.testedEdges τ q (withPosition L I)
  have hf (I) : DifferentiableAt ℝ (f I) x :=
    ((ha.1 I).differentiable (by simp)) _
  have hg (I) : DifferentiableAt ℝ (g I) x :=
    (G.testedEdges_deriv τ v j x q _ ht).1
  have hu : G.edgeTest τ L q a = fun y => ∑ I, f I y * g I y :=
    funext (G.edgeTest_sum τ L q a)
  rw [hu]
  refine ⟨DifferentiableAt.fun_sum (fun I _ => (hf I).mul (hg I)),?_⟩
  rw [wirt_eq,Frame.deriv_sum _ _ _ (fun I y => f I y * g I y)
    (fun I _ => (hf I).mul (hg I)),edgeTest_sum]
  simp only [Frame.deriv_mul _ _ (hf _) (hg _),← wirt_eq,f,g,incidence_edges _ _ _ _ _ _ _ ht,
    coeff_vertexJet ha,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  simp only [edgeTest_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include ha ht in
theorem edgeTest_word (l : List (Fin n × Fin H)) :
    wirt v j (G.edgeTest τ L q (partialJet id l a)) x =
      G.edgeTest τ L q (partialJet id (l ++ [(v,j)]) a) x +
      ∑ e, (G.lift.incidence e v : ℂ) * G.edgeTest τ L (q ++ [(e,j)]) (partialJet id l a) x := by
  have he := (G.edgeTest_deriv τ L q (ha.partialJet id l) v j x ht).2
  have hh : partialJet id [(v,j)] (partialJet id l a) = partialJet id (l ++ [(v,j)]) a := by
    funext y
    apply monomial.ext_elem
    intro I
    change Form.coeff I _ y = Form.coeff I _ y
    rw [coeff_vertexJet (ha.partialJet _ _),partialJet_wirt ha]
    simp [Finset.sum_filter]
  rw [he,hh]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeTest,edgeTest,zFactor_list,zFactor_list,List.map_append,List.map_cons,
    List.map_singleton,List.prod_append,List.prod_cons,List.prod_singleton,mul_comm _ (-yCoord _ _)]

end HTProof.Graph
end

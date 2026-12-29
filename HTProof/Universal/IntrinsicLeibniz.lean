module

public import HTProof.Universal.IntrinsicPosition

/-!
# The derivative at a vertex of a test form times the propagators

Layer U, for statement U4(b) of `SPEC.md` with a defect (section 7).

At fixed Schwinger times `edgeTest` is a function of the positions of all vertices: the value of a
linear functional on the test form times the one-forms of the edges, multiplied by the Gaussians of
the edges and by the factors of the derivatives in the shifts. A defect edge has only the one-forms
along the defect. Its Gaussian is that of a bulk edge, in all directions. If both ends lie on the
defect, this is the Gaussian of the propagator of the defect, up to a constant.

The derivative of this function in a holomorphic coordinate of the position of a vertex has two
parts (`edgeTest_deriv`). One is the same function for the derivative of the test form. The other is
the sum over the edges at the vertex, with the sign of their direction, of the functions with one
more derivative in the shift of the edge. Integrated over the positions, this gives statement U4(b)
for test forms.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Times m)

variable (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
  (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))

/-- At fixed times `τ` the function of the positions `x` given by the value of the linear functional
`L` on the test form `a` times the one-forms of the edges, multiplied by the Gaussians of the edges,
in all directions of the bulk, and by the factors of the derivatives `q` in the shifts. -/
def edgeTest (x : Fin n → Space (h+r) (t+s)) :=
  G.edgeWeight τ q x * L (posEmbed (a x) * (blocks G E h t r s).prod (x,τ))

/-- The function `edgeTest` as a sum over the coefficients of the test form. -/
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
/-- **The derivative in the position of the vertex `v`**, in the holomorphic direction `j`. It is
the function for the derivative of the test form, plus the sum over the edges at `v` of the
functions with a further derivative in the shift of the edge. The sign is `1` for an edge which
starts at `v` and `-1` for an edge which ends at `v`. -/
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

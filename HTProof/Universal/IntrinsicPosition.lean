module

public import HTProof.Universal.IntrinsicDivergence
public import HTProof.Universal.GraphPositionLeibniz

/-!
# The derivative at a vertex of the propagators

Layer U, for statement U4(b) of `SPEC.md` with a defect (section 7).

The one-forms `dy^a` and `ds^b` of the edges do not depend on the holomorphic coordinates of the
positions (`hol_blocks`). Only the Gaussians of the edges depend on them. At fixed Schwinger times
let `testedEdges` be the value of a linear functional on the product of the one-forms, multiplied by
the Gaussians and by the factors of derivatives in the shifts, as a function of the positions. Its
derivative in a holomorphic coordinate of the position of a vertex is the sum over the edges at the
vertex, with the sign of their direction, of the same functions with one more derivative in the
shift of the edge (`incidence_edges`).

A defect edge has only the one-forms along the defect, but its Gaussian here has all directions of
the bulk. So the equations hold at all positions of the vertices, not only for vertices on the
defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir Filter
variable {n m h t r s : ℕ} (G : Graph n m) (E : Finset (Fin m)) (τ : Times m)

/-- The product of the one-forms of the edges is differentiable at positive times, and the
derivatives of its coefficients in the holomorphic coordinate `a` of the vertex `v` are zero. -/
theorem hol_blocks (v : Fin n) (a : Fin (h+r))
    (j : GraphDir n m (h+r) (t+s)) {p : GraphSpace n m (h+r) (t+s)} (hp : ∀ e, 0 < p.2 e) :
    Form.DiffAt (blocks G E h t r s).prod p
      ∧ Form.mapCoeff ((holFrame v a).deriv j) (blocks G E h t r s).prod p = 0 := by
  refine Form.mapCoeff_deriv_list_prod_eq_zero (holFrame v a) j _ fun u hu => ?_
  obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
  rw [List.mem_ofFn] at hl
  obtain ⟨e, rfl⟩ := hl
  have hul := block_sub G E e hul
  rw [← lift_anchoredEdgeMap] at hul
  refine ⟨(formsAlong_facts _ _ (hp e) u hul).1, ?_⟩
  rcases List.mem_append.mp hul with h | h
  · rw [List.mem_ofFn] at h
    obtain ⟨a', rfl⟩ := h
    refine Form.mapCoeff_deriv_d_ofFun_eq_zero _ _ j
      ((contDiffAt_yCoord a' (hp e).ne').comp p (G.lift.anchoredEdgeMap e).contDiff.contDiffAt) ?_
    filter_upwards [(isOpen_time_pos e).mem_nhds (hp e)] with p' hp'
      using G.lift.holDeriv_yCoord e v a a' j hp'
  · rw [List.mem_ofFn] at h
    obtain ⟨b, rfl⟩ := h
    refine Form.mapCoeff_deriv_d_ofFun_eq_zero _ _ j
      ((contDiffAt_sCoord b (hp e)).comp p (G.lift.anchoredEdgeMap e).contDiff.contDiffAt) ?_
    filter_upwards [(isOpen_time_pos e).mem_nhds (hp e)] with p' hp'
      using G.lift.holDeriv_sCoord e v a b j hp'

variable (v : Fin n) (j : Fin (h+r)) (x : Fin n → Space (h+r) (t+s))

private theorem constant_forms (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
    (ht : ∀ e, 0 < τ e) :
    DifferentiableAt ℝ (fun y => L ((blocks G E h t r s).prod (y,τ))) x ∧
      wirt v j (fun y => L ((blocks G E h t r s).prod (y,τ))) x = 0 := by
  let i : GraphDir n m (h+r) (t+s) := pos v (Sum.inlₗ j)
  obtain ⟨hd,he⟩ := hol_blocks G E v j i (p := (x,τ)) ht
  have hl : DifferentiableAt ℝ (fun p => L ((blocks G E h t r s).prod p)) (x,τ) := by
    have hu : (fun p => L ((blocks G E h t r s).prod p)) = fun p =>
        ∑ I, Form.coeff I (blocks G E h t r s).prod p * L (monomial I) := by
      funext p
      conv_lhs => rw [Form.eq_sum_coeff (blocks G E h t r s).prod p]
      simp
    rw [hu]
    exact DifferentiableAt.fun_sum fun I _ => (hd I).mul_const _
  obtain ⟨h₁,h₂⟩ := slice_hol τ v j x hl
  rw [Form.deriv_linear_apply _ _ L hd,he,map_zero,zero_div] at h₂
  exact ⟨h₁,h₂⟩

variable (q : List (Fin m × Fin (h+r)))

/-- At fixed times `τ` the function of the positions `x` given by the value of the linear functional
`L` on the product of the one-forms of the edges, multiplied by the Gaussians of the edges and by
the factors of the derivatives `q` in the shifts. -/
def testedEdges (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s)))) (x : Fin n → Space (h+r) (t+s)) :=
  G.edgeWeight τ q x * L ((blocks G E h t r s).prod (x,τ))

/-- The derivative in the holomorphic coordinate `j` of the vertex `v` multiplies `testedEdges` by
minus the sum, with signs, of the functions `y^j` along the edges at `v`. -/
theorem testedEdges_deriv (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
    (ht : ∀ e, 0 < τ e) :
    DifferentiableAt ℝ (testedEdges G E τ q L) x ∧
    wirt v j (testedEdges G E τ q L) x =
      -G.lift.shiftFun v j (x,τ) * testedEdges G E τ q L x := by
  obtain ⟨hd,he⟩ := G.edgeWeight_deriv τ v j x q ht
  obtain ⟨hd',he'⟩ := constant_forms G E τ v j x L ht
  unfold testedEdges
  refine ⟨hd.mul hd',?_⟩
  rw [wirt_eq,Frame.deriv_mul _ _ hd hd',← wirt_eq,he,he',mul_zero,add_zero,mul_assoc]

/-- **The derivative in the position of a vertex as derivatives in the shifts.** The derivative of
`testedEdges` in the holomorphic coordinate `j` of the vertex `v` is the sum over the edges at `v`,
with the sign `1` for an edge which starts at `v` and `-1` for one which ends there, of the
functions with a further derivative in the shift of the edge. -/
theorem incidence_edges (L : Module.Dual ℂ (Grassmann (GraphDir n m (h+r) (t+s))))
    (ht : ∀ e, 0 < τ e) :
    wirt v j (testedEdges G E τ q L) x = ∑ e, (G.lift.incidence e v : ℂ) *
      testedEdges G E τ ((e,j)::q) L x := by
  rw [(testedEdges_deriv G E τ v j x q L ht).2,shiftFun,← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [testedEdges,testedEdges,edgeWeight,edgeWeight,zFactor_list,zFactor_list,List.map_cons,List.prod_cons,
    lift_anchoredEdgeMap]
  ring


end HTProof.Graph.Defect.Intrinsic
end

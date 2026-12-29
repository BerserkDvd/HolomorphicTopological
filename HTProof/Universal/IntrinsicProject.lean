module

public import HTProof.Universal.DefectTestSplit
public import HTProof.Universal.IntrinsicGauss

/-!
# The form of a graph on the configurations with vertices on the defect

Layer U, for statement U8(c) of `SPEC.md` with a defect (section 7). The bulk is `ℂ^(h+r) × ℝ^(t+s)`
and the defect is `ℂ^h × ℝ^t`.

The form `source` of a graph with bulk and defect edges is defined at all positions of the vertices:
it is the test form times the form `kernel` of the edges. The theorem `projected` says that its
restriction to the configurations with the vertices in `D` on the defect is the test form times the
product of the propagators of the edges, in their order, and times the factors of the derivatives in
the shifts.

* `piece`, `kernel_eq`: the form `kernel` is the function `mult` times the product over the edges of
  their one-forms with the Gaussians in all directions. A defect edge has an additional constant
  factor, `adjust`.
* `project_piece`: on the configurations with the vertices in `D` on the defect the factor of an
  edge is its propagator, of the bulk or of the defect. For a defect edge the normal coordinates
  vanish there, and `adjust` turns the constant `π^(-(t+s)/2)` of the Gaussian into `π^(-t/2)`
  (`adjusted`).
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))

/-- The factor of the edge `e` in the form `kernel`: its one-forms times the Gaussian in all
directions of the bulk. For a defect edge the one-forms are those along the defect, and the constant
of the Gaussian is that of the defect. -/
def piece (h t r s : ℕ) (e : Fin m) : Form (X n m h t r s) (J n m h t r s) :=
  Form.ofFun (fun p => adjust E t s e * weightAt 0 (G.edgeMap e p)) *
    (block G E h t r s e).prod

/-- The form `kernel` is the function `mult` times the product of the factors of the edges, in their
order. -/
theorem kernel_eq :
    kernel G E u t s = Form.ofFun (mult G E u t s) * (List.ofFn (piece G E h t r s)).prod := by
  have hw := Form.prod_ofFn_ofFun_mul
    (fun e (p : X n m h t r s) => adjust E t s e * weightAt 0 (G.edgeMap e p))
    (fun e => (block G E h t r s e).prod)
  unfold piece
  rw [hw,← mul_assoc,kernel,blocks,List.prod_flatten,List.map_ofFn]
  congr 1
  funext p
  simp only [Pi.mul_apply,Form.ofFun,weight,anchoredWeight,planeWave,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,Complex.exp_zero,one_mul,lift_anchoredEdgeMap,Finset.prod_mul_distrib,
    map_mul]

variable (he : E ⊆ G.edgeSet D)

include he in
/-- If the vertices in `D` are on the defect, the Gaussian of a defect edge in all directions, with
the constant `adjust`, is the Gaussian of the propagator of the defect. -/
theorem adjusted {p : X n m h t r s} (ho : On D p) (e : Fin m) (hi : e ∈ E) :
    adjust E t s e * weightAt 0 (G.edgeMap e p) =
      weightAt 0 (along h t r s (G.edgeMap e p)) := by
  have hπ : ((Real.pi ^ (-((t+s : ℕ) : ℝ)/2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hz := normal_zero D G E he ho hi
  rw [adjust,ite_eq_left hi,weightAt,← mul_assoc,div_mul_cancel₀ _ hπ,weightAt]
  simp only [Fin.sum_univ_add,along,block_apply,sCoord,yCoord,hz.1,hz.2]
  simp

include he in
/-- If the vertices in `D` are on the defect, the restriction of the factor of an edge is its
propagator at zero shift, of the bulk or of the defect. -/
theorem project_piece {p : X n m h t r s} (ho : On D p) (e : Fin m) (hp : 0 < p.2 e) :
    ExteriorAlgebra.map (proj D m h t r s) (piece G E h t r s e p) =
      edge D G E h t r s e 0 p := by
  by_cases hi : e ∈ E
  · have hx : piece G E h t r s e p = propagatorAlong (graphFrame n m (h+r) (t+s))
        ((along h t r s).comp (G.edgeMap e)) 0 p := by
      simp only [piece,block,hi,↓reduceIte,propagatorAlong,Pi.mul_apply,Form.ofFun,
        ContinuousLinearMap.comp_apply,adjusted D G E he ho e hi]
    rw [hx,edge,ite_eq_left hi]
    exact (propagatorAlong_comp _ _ (ContinuousLinearMap.id ℝ _) Subtype.val
      (fun _ => rfl) (fun _ => rfl) ((along h t r s).comp (G.edgeMap e)) 0 hp).symm
  · simp only [piece,block,hi,↓reduceIte,edge,adjust,one_mul]
    exact (Defect.edge D G e _ hp).symm

include he in
/-- **The restriction of the form of a graph.** On the configurations with the vertices in `D` on
the defect, at positive times, the restriction of `source` is the test form times the product of the
propagators of all edges, times the factors of the derivatives in the shifts. -/
theorem projected (z : Points D h t r s m) (hp : ∀ i, 0 < z.2 i) :
    ExteriorAlgebra.map (proj D m h t r s) (source G E u a (ambient D z)) =
      G.lift.zFactor u (ambient D z) • (pullForm D m h t r s (a (ambient D z).1) *
        product D G E h t r s 0 (ambient D z)) := by
  rw [source,kernel_eq,Pi.mul_apply,Form.ofFun,mult_eq D G E u he,← Algebra.smul_def,
    mul_smul_comm,map_smul]
  simp only [map_mul,pullForm,AlgHom.comp_apply,product,List.ofFn_eq_map,
    Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun e _ =>
    project_piece D G E he (on_ambient D z) e (hp e))

end HTProof.Graph.Defect.Intrinsic
end

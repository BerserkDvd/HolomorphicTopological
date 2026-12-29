module

public import HTProof.Universal.IntrinsicInsert
public import HTProof.Universal.SingleVertex

/-!
# The form of a graph with defect edges is closed

Layer U, for statement U1 of `SPEC.md` with a defect (section 7). The propagator of a defect edge
depends only on the positions along the defect. For the estimates it is replaced by a form on all
positions in the bulk: its one-forms are those along the defect, and its Gaussian factor is that of
the bulk times the constant `adjust`. If the ends of the edge are on the defect, this is the
propagator of the defect (`IntrinsicProject.lean`). The Gaussian factors of the bulk decay in all
directions.

* `kernel`: the product of these forms for all edges, with the factors of the derivatives in the
  shifts.
* `closed`: it is closed at the positions with the vertices `D` on the defect, at positive times.
* `d_source`: so the differential of its product with a test form `a` is the product with the
  differential of `a`, at these points.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m)
open Grassmann
variable (E : Finset (Fin m)) {k : ℕ}
variable (u : Fin k → Fin m × Fin (h+r))

/-- The constant which replaces the normalization `π^(-(t+s)/2)` of the heat kernel of the bulk by
the normalization `π^(-t/2)` of the heat kernel of the defect, if `e` is a defect edge. It is one
for a bulk edge. -/
def adjust (t s : ℕ) (e : Fin m) : ℂ :=
  if e ∈ E then ((Real.pi ^ (-(t : ℝ)/2) : ℝ) : ℂ) /
    ((Real.pi ^ (-((t+s : ℕ) : ℝ)/2) : ℝ) : ℂ) else 1

/-- The product of the Gaussian factors of all edges. All of them are Gaussian factors of the bulk,
and those of the defect edges are multiplied by `adjust`. -/
def weight (p : X n m h t r s) :=
  (∏ e, adjust E t s e) * G.lift.anchoredWeight 0 0 p

/-- The product over the edges of the propagators, extended to all positions in the bulk, times the
factors of the derivatives `u` in the shifts. It is set to zero if one of these derivatives is a
normal derivative at a defect edge. -/
def kernel (t s : ℕ) : Form (X n m h t r s) (J n m h t r s) :=
  Form.ofFun (fun p => mult G E u t s p * weight G E p) * (blocks G E h t r s).prod

variable {p : X n m h t r s} (he : E ⊆ G.edgeSet D) (ho : On D p)
  (hp : ∀ e, 0 < p.2 e)

include he ho hp in
/-- At the positions with the vertices `D` on the defect and at positive times, the logarithmic
differential of the product of the Gaussian factors is a combination of the one-forms of the
edges. -/
theorem log_weight :
    Form.LogDiffIn (graphFrame n m (h+r) (t+s)) (spanAt G E p) (weight G E) p := by
  have h0 : Form.LogDiffIn (graphFrame n m (h+r) (t+s)) (spanAt G E p)
      (fun _ => ∏ e, adjust E t s e) p := by
    refine ⟨differentiableAt_const _,0,Submodule.zero_mem _,?_⟩
    rw [Form.d_ofFun_eq_sym _ (hasFDerivAt_const _ p),Frame.sym_zero,smul_zero]
  unfold weight
  simp only [anchoredWeight,planeWave,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    Complex.exp_zero,one_mul,lift_anchoredEdgeMap]
  exact h0.mul (Form.LogDiffIn.prod _ (log_edge D G E he ho hp))

include he ho hp in
/-- **The product of the propagators is closed** at the positions with the vertices `D` on the
defect, at positive times. -/
theorem closed :
    Form.DiffAt (kernel G E u t s) p ∧
    Form.d (graphFrame n m (h+r) (t+s)) (kernel G E u t s) p = 0 := by
  let F := graphFrame n m (h+r) (t+s)
  have hf : ∀ v ∈ blocks G E h t r s, Form.DiffAt v p ∧
      (∃ w, v p = ExteriorAlgebra.ι ℂ w) ∧ Form.d F v p = 0 := by
    intro v hv
    obtain ⟨l,hl,hvl⟩ := List.mem_flatten.mp hv
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hl
    exact formsAlong_facts F (G.edgeMap e) (hp e) v (block_sub G E e hvl)
  have hw := log_weight D G E he ho hp
  have hm : DifferentiableAt ℝ (mult G E u t s) p := (poly_mult G E u).1 _ _ hp
  have hd := hm.fun_mul hw.1
  refine ⟨Form.diffAt_mul (Form.diffAt_ofFun hd) (Form.d_list_prod_eq_zero F _ hf).1,
    Form.closed_of_span F _ hf hd ?_⟩
  rw [Form.d_ofFun_mul_fun F hm hw.1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw.d_mem)
    (Submodule.smul_mem _ _ (mult_mem G E u hp))

/-- The form of the graph in the positions and the times: the test form `a` times the
propagators. -/
def source (a : TestForm n (h+r) (t+s)) (p : X n m h t r s) :=
  posEmbed (a p.1) * kernel G E u t s p

include he ho hp in
/-- **U1 for a graph with defect edges.** At the positions with the vertices `D` on the defect, the
differential of the form of the graph is the form for the differential of the test form. -/
theorem d_source {a : TestForm n (h+r) (t+s)} (ha : IsTestData a) :
    Form.d (graphFrame n m (h+r) (t+s)) (source G E u a) p =
      source G E u (Form.d (posFrame _ _ _) a) p := by
  have hA := d_pullPos (m := m) (show Form.DiffAt a p.1 from
    fun I => ((ha.1 I).differentiable (by simp)).differentiableAt)
  have hh := closed D G E u he ho hp
  rw [show source G E u a = pullPos a * kernel G E u t s from rfl]
  rw [Form.d_mul_of_closed _ hA.1 hh.1 hh.2,hA.2]
  rfl

end HTProof.Graph.Defect.Intrinsic
end

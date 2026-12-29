module

public import HTProof.Universal.DefectShift
public import HTProof.Universal.IntrinsicLeibniz

/-!
# Integration by parts at a vertex for the faces

Layer U, for statement U4(b) of `SPEC.md` with a defect (section 7).

Let the graph be connected, and let `j` be a holomorphic direction in which the vertex `v` can move
(`Allowed`): a direction along the defect if `v` is on the defect, and any direction if `v` is in
the bulk. The flux `flow` through the face of an edge `e` is the integral over the positions of the
coefficient of all differentials in `dt_e` times the form of the graph.

* `restricted_test`: on the configurations with the vertices in `D` on the defect, a linear
  functional of the form `source` is a function `edgeTest` of the positions, up to a constant factor
  of the functional.
* `integrated_wirt`: the integral over the positions of the derivative of this function in the
  coordinate `j` of `v` is zero.
* `flow_vertex`: so the flux through the face of an edge for the derivative of the test form is
  minus the sum over the edges at `v`, with the sign of their direction, of the fluxes with a
  further derivative in the shift of the edge.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open scoped Classical
open Grassmann GraphDir MeasureTheory Filter Topology
variable {n m h t r s k : ℕ} (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m))
  (had : E ⊆ G.edgeSet D)

include had

/-- If the vertices in `D` are on the defect, the value of the linear functional `l` on the form
`source` is the function `edgeTest` for a multiple of `l`. The factor is the product of the
constants `adjust` of the defect edges. -/
theorem restricted_test (q : List (Fin m × Fin (h+r))) (a : TestForm n (h+r) (t+s))
    (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ) (z : Points D h t r s m) :
    l (source G E q.get a (ambient D z)) =
      edgeTest G E z.2 ((∏ e, adjust E t s e) • l) q a (merge D h t r s z.1) := by
  rw [source,kernel,Pi.mul_apply,Form.ofFun,mult_eq D G E q.get had z,← Algebra.smul_def,
    mul_smul_comm,map_smul,smul_eq_mul]
  simp only [edgeTest,edgeWeight,LinearMap.smul_apply,smul_eq_mul,weight,ambient]
  ring

variable {τ : Times m} (ht : ∀ i, 0 < τ i) (q : List (Fin m × Fin (h+r)))
  (a : TestForm n (h+r) (t+s))

include ht in
/-- The integral over the positions of the derivative of the function `edgeTest`, in a direction `j`
in which the vertex `v` can move, is zero. -/
theorem integrated_wirt (hg : G.Connected) (ha : IsTestData a)
    (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))
    (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ) :
    (∫ z : Config D h t r s,
      wirt v j (edgeTest G E τ ((∏ e, adjust E t s e) • l) q a) (merge D h t r s z)) = 0 := by
  let M := merge D h t r s
  let f := edgeTest G E τ ((∏ e, adjust E t s e) • l) q a
  let F := fun p : Config D h t r s × Times m => l
    (source G E q.get a (M p.1,p.2))
  have hb : FibreDominated volume F τ :=
    ((gauss G E q.get a hg ha l).restrict_fibre M (merge_norm D)).fibreDominated
      (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes ht
  have he : f ∘ M = fun z => F (z,τ) := by
    funext z
    exact (restricted_test D G E had q a l (z,τ)).symm
  have hd (z) : DifferentiableAt ℝ F (z,τ) := by
    obtain ⟨_,_,hr,_,H⟩ := hb
    exact (H z τ (Metric.mem_ball_self hr)).1
  have hx (b : Config D h t r s) (z : Config D h t r s) :
      fderiv ℝ f (M z) (M b) = fderiv ℝ F (z,τ) (b,0) := by
    have hf : DifferentiableAt ℝ f (M z) := (edgeTest_deriv G E τ _ q ha v j _ ht).1
    have h₁ := (hf.hasFDerivAt.comp z M.hasFDerivAt).fderiv
    have h₂ : HasFDerivAt (fun y => F (y,τ)) ((fderiv ℝ F (z,τ)).comp
        (ContinuousLinearMap.inl ℝ (Config D h t r s) (Times m))) z :=
      (hd z).hasFDerivAt.comp (f := fun y : Config D h t r s => (y,τ)) z (hasFDerivAt_prodMk_left z τ)
    rw [he] at h₁
    exact DFunLike.congr_fun (h₁.symm.trans h₂.fderiv) b
  obtain ⟨b,hb₁⟩ := direction D (t := t) (s := s) v j hv 1
  obtain ⟨c,hc₁⟩ := direction D (t := t) (s := s) v j hv (-Complex.I)
  change (∫ z, wirt v j f (M z)) = 0
  simp only [wirt,← hb₁,← hc₁,show merge D h t r s = M from rfl,hx]
  rw [integral_div,integral_add (hb.integrable_fderiv_apply _)
    ((hb.integrable_fderiv_apply _).const_mul Complex.I),integral_const_mul,
    hb.integral_fderiv_fibre,hb.integral_fderiv_fibre]
  simp

variable (hg : G.Connected)
  (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))

include hg ha hv

/-- **Statement U4(b) for the faces.** The flux through the face of the edge `i` for the derivative
of the test form in the coordinate `j` of the vertex `v` is minus the sum over the edges at `v`,
with signs, of the fluxes with a further derivative in the shift of the edge. -/
theorem flow_vertex (i : Fin m) {τ : Times m} (ht : ∀ e, 0 < τ e) :
    flow D G E q.get (partialJet id [(v,j)] a) i τ =
      ∑ e, -(G.lift.incidence e v : ℂ) * flow D G E ((e,j)::q).get a i τ := by
  have h₁ := (dominated D E q.get hg (ha.partialJet id [(v,j)]) ht (GraphDir.time i)).integrable
  have h₂ (e : Fin m) (_ : e ∈ Finset.univ) :=
    (dominated D E ((e,j)::q).get hg ha ht (GraphDir.time i)).integrable.const_mul
      (G.lift.incidence e v : ℂ)
  simp only [flow,neg_mul,Finset.sum_neg_distrib]
  simp only [← integral_const_mul]
  rw [eq_neg_iff_add_eq_zero,← integral_finsetSum _ h₂,
    ← integral_add h₁ (integrable_finsetSum _ h₂)]
  refine Eq.trans ?_ (integrated_wirt D G E had ht q a hg ha v j hv (current D m h t r s (GraphDir.time i)))
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [field,restricted_test D G E had,(edgeTest_deriv G E τ _ q ha v j _ ht).2]

end HTProof.Graph.Defect.Intrinsic
end

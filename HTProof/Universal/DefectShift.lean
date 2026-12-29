module

public import HTProof.Universal.DefectGraphValue

/-!
# Integration by parts in the position of one vertex

Layer U, for statement U4(b) of `SPEC.md` with a defect (section 7). The bulk is
`ℂ^(h+r) × ℝ^(t+s)`, the defect is `ℂ^h × ℝ^t`, and `D` is the set of the vertices on the defect.
The graph is connected. A vertex in the bulk can be moved in every holomorphic direction `j`, and a
vertex on the defect only in the directions `j < h` along the defect. These are the allowed pairs of
a vertex and a direction (`Allowed`).

* `integrated_wirt`: at fixed positive Schwinger times the integral over all positions of the
  holomorphic derivative of the integrand in an allowed direction is zero.
* `position_vertex`, `graphValue_vertex`: hence the integral with the holomorphic derivative of the
  test form in an allowed direction of the position of `v` is minus the signed sum of the integrals
  with one more derivative in the shift of an edge at `v`. The first statement is at fixed times,
  and the second one is for the integral over the times in `(0,L]`. Here the graph has an edge and a
  vertex on the defect, and the defect is smaller than the bulk.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir
open scoped Classical
variable {n m h t r s : ℕ} (D : Finset (Fin n)) (G : Graph n m) (C : Finset (Fin n))

open MeasureTheory

/-- If `v` is in the bulk or `j` is a direction along the defect, there is a configuration with the
vertices `D` on the defect in which the holomorphic coordinate `j` of `v` is `c` and all other
coordinates of the vertices are zero. -/
theorem direction (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j)) (c : ℂ) :
    ∃ b : Config D h t r s, merge D h t r s b = Pi.single v (Pi.single j c,0) := by
  induction j using Fin.addCases with
  | left i => exact ⟨_,merge_tangent D v i c⟩
  | right i =>
    have hn : v ∉ D := fun he => by
      have hi : h + i.val < h := hv he
      omega
    obtain ⟨u,hu⟩ := (outerVertex D).surjective ⟨v,Finset.mem_compl.mpr hn⟩
    exact ⟨_,(merge_normal D u i c).trans (by rw [hu])⟩

variable {τ : Times m} (ht : ∀ i, 0 < τ i) (q : List (Fin m × Fin (h+r)))
  (a : TestForm n (h+r) (t+s))

include ht in
/-- At positive times the integrand `positionKernel` is the function `edgeTest` of the positions of
all vertices, for the linear functional `top` on the forms. -/
theorem position_edge (z : Config D h t r s) :
    positionKernel D G q.get a τ z =
      G.edgeTest τ (top D m h t r s) q a (merge D h t r s z) := by
  let p := (merge D h t r s z,τ)
  have he : G.edgeTest τ (top D m h t r s) q a p.1 =
      top D m h t r s (source G q.get a p) := by
    rw [source,map_smul,smul_eq_mul]
    rfl
  rw [he,top,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    projected _ _ _ _ p ht,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_assoc _ _ _

include ht in
/-- **Integration by parts.** For a connected graph and a test form, at positive times, the integral
over the configurations of the holomorphic derivative of `edgeTest` in an allowed direction `j` of
the position of `v` is zero, for every linear functional `l` on the forms. -/
theorem integrated_wirt (hg : G.Connected) (ha : IsTestData a)
    (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))
    (l : Grassmann (J n m h t r s) →ₗ[ℂ] ℂ) :
    (∫ z : Config D h t r s,
      wirt v j (G.edgeTest τ l q a) (merge D h t r s z)) = 0 := by
  let M := merge D h t r s
  let f := G.edgeTest τ l q a
  let F := fun p : Config D h t r s × Times m => l
    (source G q.get a (M p.1,p.2))
  have hb : FibreDominated volume F τ :=
    ((gauss G q.get a hg ha l).restrict_fibre M (merge_norm D)).fibreDominated
      (μ := (volume : Measure (JointSpace n Dᶜ.card h t r s))) isOpen_posTimes ht
  have he : f ∘ M = fun z => F (z,τ) := by
    funext z
    simp only [f,F,Function.comp_apply,edgeTest,source,map_smul,smul_eq_mul]
  have hd (z) : DifferentiableAt ℝ F (z,τ) := by
    obtain ⟨_,_,hr,_,H⟩ := hb
    exact (H z τ (Metric.mem_ball_self hr)).1
  have hx (b : Config D h t r s) (z : Config D h t r s) :
      fderiv ℝ f (M z) (M b) = fderiv ℝ F (z,τ) (b,0) := by
    have hf : DifferentiableAt ℝ f (M z) := (G.edgeTest_deriv τ _ q ha v j _ ht).1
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

variable (hg : G.Connected) (hm : 0 < m) (hd : D.Nonempty) (hc : 0 < r+s)
  (ha : IsTestData a) (v : Fin n) (j : Fin (h+r)) (hv : Allowed D h r (v,j))

include hg hm hd hc ha hv

include ht in
/-- **U4(b) at fixed times.** The integral with the derivative of the test form in an allowed
direction `j` of the position of `v` is minus the sum over the edges `e` of `incidence e v` times
the integral with one more derivative in the shift of `e`. The factor `incidence e v` is `1` if `e`
starts at `v`, `-1` if it ends there, and zero otherwise. -/
theorem position_vertex :
    positionFibre D G q.get (partialJet id [(v,j)] a) τ =
      ∑ e, -(G.lift.incidence e v : ℂ) * positionFibre D G ((e,j)::q).get a τ := by
  have h₁ := positionKernel_integrable D G q.get _ hm hg hd hc
    (ha.partialJet id [(v,j)]) τ ht
  have h₂ (e : Fin m) (_ : e ∈ Finset.univ) :=
    (positionKernel_integrable D G ((e,j)::q).get _ hm hg hd hc ha τ ht).const_mul
      (G.lift.incidence e v : ℂ)
  simp only [positionFibre,neg_mul,Finset.sum_neg_distrib]
  simp only [← integral_const_mul]
  rw [eq_neg_iff_add_eq_zero,← integral_finsetSum _ h₂,
    ← integral_add h₁ (integrable_finsetSum _ h₂)]
  refine Eq.trans ?_ (integrated_wirt D G ht q a hg ha v j hv (top D m h t r s))
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [position_edge _ _ ht,(G.edgeTest_deriv τ _ q ha v j _ ht).2]

/-- **U4(b) for the integral over the times** in `(0,L]`: the integral with the derivative of the
test form in an allowed direction `j` of the position of `v` is minus the signed sum of the
integrals with one more derivative in the shift of an edge at `v`. -/
theorem graphValue_vertex {L : ℝ} (hL : 0 < L) :
    graphValue D G q.get (partialJet id [(v,j)] a) L =
      ∑ e, -(G.lift.incidence e v : ℂ) * graphValue D G ((e,j)::q).get a L := by
  simp only [graphValue,← integral_const_mul]
  rw [← integral_finsetSum _ fun e _ =>
    (positionFibre_integrable D G ((e,j)::q).get _ hm hg hd hc ha hL).const_mul
      (-(G.lift.incidence e v : ℂ))]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ hτ => ?_
  exact position_vertex D G (fun e => (hτ e (Set.mem_univ _)).1) q a hg hm hd hc ha v j hv

end HTProof.Graph.Defect
end

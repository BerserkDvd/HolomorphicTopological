module

public import HTProof.Universal.IntrinsicRelative
public import HTProof.Universal.IntrinsicCollision
public import HTProof.Universal.DefectCollision
public import HTProof.Universal.GraphPartialJet
public import HTProof.Analysis.GrassmannIdentify

/-!
# The flux of a subgraph with `τ = 0` depends only on the test form with identified differentials

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). Let `S` be a set of vertices of
a graph with defect edges, with `τ(G[S]) = 0`, and let `e` be an edge of the induced graph `G[S]`.
Consider the flux through the faces `t_e = const` as a function of the test form.

* `field_trace`: its density is given by a linear functional of the test form (`traceForm`).
* `trace_partial`: the value does not change if the differentials of the positions of vertices in
  `S` are identified with each other by a map `ρ`. The coefficients of the test form still depend on
  all positions.
* `flow_partial`: so two test forms have the same flux if they agree after this identification and
  after the restriction to the configurations with the vertices `D` on the defect.
* `collision_congr`: for the contribution of the whole graph the differentials of all vertices can
  be identified with those of one vertex `v`. If `v` is on the defect, the normal differentials
  become zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect.Intrinsic
open Grassmann GraphDir MeasureTheory Filter Topology
open scoped Classical
variable {n m k h t r s : ℕ} {D : Finset (Fin n)} {G : Graph n m}
  {E : Finset (Fin m)} {S : Finset (Fin n)} {e : Fin m}

/-- The value of the form of the graph with the additional factor `dt_e`, as a linear functional of
the test form at the point `p`: the top coefficient of `dt_e` times the test form times the
propagators, restricted to the configurations with the vertices `D` on the defect. -/
def traceForm (D : Finset (Fin n)) (G : Graph n m) (E : Finset (Fin m)) (e : Fin m) (p : X n m h t r s) :
    Grassmann (PosDir n (h+r) (t+s)) →ₗ[ℂ] ℂ :=
  coeff Finset.univ ∘ₗ
    LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))) ∘ₗ
    LinearMap.mulRight ℂ (product D G E h t r s 0 p) ∘ₗ (pullForm D m h t r s).toLinearMap

/-- If `τ(G[S]) = 0` and `e` is an edge of `G[S]`, the value of `traceForm` at positive times does
not change if the differentials of the positions of vertices in `S` are identified by a map `ρ`.
This map sends some vertices of `S` to vertices of `S` and fixes all others. -/
theorem trace_partial {p : X n m h t r s} (hp : ∀ i, 0 < p.2 i)
    (ht : tau D G E S h t r s = 0) (he : e ∈ G.edgeList S)
    (ρ : Fin n → Fin n) (hρ : ∀ i, ρ i = i ∨ i ∈ S ∧ ρ i ∈ S)
    (a : Grassmann (PosDir n (h+r) (t+s))) :
    traceForm D G E e p a = traceForm D G E e p (partialPull ρ a) := by
  let R := fun j : PosDir n (h+r) (t+s) => toLex (ρ (ofLex j).1,(ofLex j).2)
  change _ = traceForm D G E e p (identify R a)
  refine apply_identify R _ (fun x j => ?_) a
  rcases hρ (ofLex j).1 with hh|⟨hj,hr⟩
  · have hz : R j = j := by simp [R,hh]
    rw [hz]
  have hz := relative_pos hp ht he 0 hj hr (ofLex j).2
  let T := ExteriorAlgebra.ι ℂ (proj D m h t r s (timeVec e))
  let P := product D G E h t r s 0 p
  let A := pullForm D m h t r s
  have swap (i : PosDir n (h+r) (t+s)) :
      T * (A (x * θ i) * P) = involute (A x) * (-(A (θ i) * (T * P))) := by
    have hn : involute (A (θ i)) = - A (θ i) := by
      simp only [A,pullForm,AlgHom.comp_apply,posEmbed_θ]
      rw [θ,ExteriorAlgebra.map_apply_ι]
      exact CliffordAlgebra.involute_ι _
    rw [map_mul,mul_assoc,← mul_assoc,show T * A x = _ from ι_mul _ _,mul_assoc,
      ← mul_assoc T,show T * A (θ i) = _ from ι_mul _ _,hn,neg_mul,neg_mul,mul_assoc]
  change coeff Finset.univ (T * (A (x * θ j) * P)) =
    coeff Finset.univ (T * (A (x * θ (R j)) * P))
  rw [swap,swap]
  change A (θ j) * (T * P) = A (θ (R j)) * (T * P) at hz
  rw [hz]

/-- The density of the flux in the direction of the time of `e` is `traceForm` of the test form,
times the normalization and the factors of the derivatives in the shifts. -/
theorem field_trace (had : E ⊆ G.edgeSet D) (u : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
    (z : Points D h t r s m) (hp : ∀ i, 0 < z.2 i) :
    field D G E u a (GraphDir.time e) z =
      normalization D h r * (G.lift.zFactor u (ambient D z) *
        traceForm D G E e (ambient D z) (a (ambient D z).1)) := by
  simp only [field,current,top,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.smul_apply,
    AlgHom.toLinearMap_apply,map_mul,projected D G E u a had z hp,mul_smul_comm,map_smul,smul_eq_mul,
    traceForm,LinearMap.mulRight_apply,θ,ExteriorAlgebra.map_apply_ι,timeVec]

/-- **The flux depends only on the identified test form.** Let `τ(G[S]) = 0`. Two test forms which
agree after the identification by `ρ` and after the restriction to the configurations with the
vertices `D` on the defect have the same flux through the faces `t_e = const` of an edge `e` of
`G[S]`. -/
theorem flow_partial (had : E ⊆ G.edgeSet D) (u : Fin k → Fin m × Fin (h+r)) {a b : TestForm n (h+r) (t+s)}
    {τ : Times m} (hp : ∀ i, 0 < τ i) (ht : tau D G E S h t r s = 0)
    (he : e ∈ G.edgeList S) (ρ : Fin n → Fin n) (hρ : ∀ i, ρ i = i ∨ i ∈ S ∧ ρ i ∈ S)
    (hab : ∀ x, pullForm D m h t r s (partialPull ρ (a x)) =
      pullForm D m h t r s (partialPull ρ (b x))) :
    flow D G E u a e τ = flow D G E u b e τ := by
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace had _ _ _ hp,field_trace had _ _ _ hp,
    trace_partial (p := ambient D (z,τ)) hp ht he ρ hρ (a _),
    trace_partial (p := ambient D (z,τ)) hp ht he ρ hρ (b _)]
  simp only [traceForm,LinearMap.comp_apply,AlgHom.toLinearMap_apply,hab]

namespace Diagram
variable (d : Diagram h t r s) (hc : 0 < r+s)
include hc

/-- The contribution of the whole graph is the same for two test forms if they agree after the
identification of all differentials with those of one vertex `v` and after the restriction to the
configurations with the vertices on the defect. -/
theorem collision_congr (v : Fin d.n) (b : Probe d.n h t r s)
    (hab : ∀ x, pullForm d.D (d.m+1) h t r s (partialPull (fun _ => v) (d.a x)) =
      pullForm d.D (d.m+1) h t r s (partialPull (fun _ => v) (b.a x))) :
    d.collision = (d.retest b).collision := by
  by_cases ht : d.Tight
  · have he (L : ℝ) (hL : 0 < L) : d.anomaly L = (d.retest b).anomaly L := by
      apply tendsto_nhds_unique (d.lower_limit hc hL)
      refine ((d.retest b).lower_limit hc hL).congr'
        (eventually_nhdsWithin_of_forall fun ε hε => ?_)
      unfold lower
      refine Finset.sum_congr rfl fun e _ => ?_
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hp := insertNth_pos e (show 0 < ε from hε)
        (t' := x) (fun j => (show 0 < ε from hε).trans_le (hx.1 j))
      exact congrArg (fun c : ℂ => (-1 : ℂ)^d.positionDegree * c)
        (flow_partial d.allowed d.q hp ht.1 ((d.G.mem_edgeList Finset.univ e).mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
          (fun _ => v) (fun _ => .inr ⟨Finset.mem_univ _,Finset.mem_univ _⟩) hab).symm
    have hlim : Tendsto (d.retest b).anomaly (𝓝[>] 0) (𝓝 d.collision) :=
      (d.collapse hc).congr' (eventually_nhdsWithin_of_forall fun L hL => he L hL)
    exact hlim.limUnder_eq.symm
  · rw [d.collision_zero hc ht,(d.retest b).collision_zero hc ht]

end Diagram
end HTProof.Graph.Defect.Intrinsic
end

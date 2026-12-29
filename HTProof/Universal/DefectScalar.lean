module

public import HTProof.Universal.DefectInducedLimit
public import HTProof.Universal.DefectTop

/-!
# Reduction to the volume form of the defect at one vertex

Layer U, for statement U8(d) of `SPEC.md` with a defect (section 7). The volume form of the defect
is the product of the differentials `dx̄^a` and `dx^b` of its coordinates. In a test form `a`
identify the differentials of the positions of all vertices and restrict them to the defect. The
coefficient of the volume form in the result is a function of all positions (`Probe.scalar`). The
test form `a.scalarize v` is this function times the volume form of the defect at the vertex `v`.

Let the graph be connected and let `v` lie on the defect. By `local_scalar` the limit `localValue`
is the same for `a` and for `a.scalarize v`. If `τ = 0` for the whole graph, the fluxes agree
already at positive Schwinger times (`flow_scalar`). Otherwise both limits are zero.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ} {D : Finset (Fin n)} {G : Graph n m} {v : Fin n}

namespace Probe
variable (a : Probe n h t r s)

/-- The coefficient of the volume form of the defect in the test form, after the differentials of
the positions of all vertices are identified and restricted to the defect. It is a function of the
positions of all vertices. -/
def scalar (x : Positions n (h+r) (t+s)) := scalarTrace n h t r s (a.a x)

/-- The function `Probe.scalar` is smooth with bounded derivatives. -/
theorem bounded : BoundedDerivs a.scalar := by
  let c := fun I => scalarTrace n h t r s (monomial I)
  have he : a.scalar = fun x => ∑ I, c I * Form.coeff I a.a x := by
    funext x
    unfold scalar
    rw [Form.eq_sum_coeff a.a x]
    simp only [map_sum,map_smul,smul_eq_mul,c,mul_comm]
  rw [he]
  exact BoundedDerivs.sum _ _ fun i _ =>
    BoundedDerivs.const_mul ⟨a.test.1 i,a.test.2.1 i⟩ _

/-- The test form which is the function `Probe.scalar` times the volume form of the defect at the
vertex `v`. -/
def scalarize (v : Fin n) : Probe n h t r s where
  a x := a.scalar x • rootVolume v h t r s
  test := by
    obtain ⟨w,K,hK,hw⟩ := a.test.2.2
    exact scalar_test a.scalar ⟨a.bounded.1,by simpa using a.bounded.2⟩ w hK
      (fun x hx => by simp [scalar,hw x hx]) _

end Probe

variable (u : Fin k → Fin m × Fin (h+r))

/-- If `τ = 0` for the whole graph and `v` lies on the defect, the flux is the same for the test
forms `a` and `a.scalarize v`. -/
theorem flow_scalar (hv : v ∈ D) (ht : tau D G Finset.univ h t r s = 0)
    (a : Probe n h t r s) (e : Fin m) {τ : Times m} (hp : ∀ i, 0 < τ i) :
    flow D G u a.a e τ = flow D G u (a.scalarize v).a e τ := by
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace _ _ _ hp,field_trace _ _ _ hp,
    trace_scalar (p := ambient D (z,τ)) hv ht e hp (a.a _)]
  simp only [Probe.scalarize,Probe.scalar,map_smul,smul_eq_mul]

/-- **Reduction to one function.** For a connected graph with the vertex `v` on the defect the limit
`localValue` is the same for the test forms `a` and `a.scalarize v`. -/
theorem local_scalar (hg : G.Connected) (hv : v ∈ D) (hc : 0 < r+s)
    (a : Probe n h t r s) :
    localValue D G u a = localValue D G u (a.scalarize v) := by
  cases m with
  | zero => rfl
  | succ m =>
    by_cases ht : tau D G Finset.univ h t r s = 0
    · have ha := (local_marked D G u (h := h) (t := t) hg ⟨v,hv⟩ hc).2
      refine tendsto_nhds_unique (ha a) ((ha (a.scalarize v)).congr'
        (eventually_nhdsWithin_of_forall fun L hL => ?_))
      have hl : 0 < L := hL
      rw [probeFlux,probeFlux,rimFlux,rimFlux]
      refine Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_timeCube ?_
      intro y hy
      have hp := insertNth_pos e hl (t' := L • y)
        (fun i => mul_pos hl (hy i (Set.mem_univ i)).1)
      dsimp only
      rw [flow_scalar u hv ht a e hp]
    · let d : Diagram h t r s := ⟨n,m,k,D,⟨v,hv⟩,G,hg,_,a.test,u⟩
      change localValue d.D d.G d.q a = localValue d.D d.G d.q (a.scalarize v)
      rw [d.localValue_eq hc,d.localValue_eq hc,(d.retest a).collision_zero hc (fun h => ht h.1),
        (d.retest (a.scalarize v)).collision_zero hc (fun h => ht h.1)]

end HTProof.Graph.Defect
end

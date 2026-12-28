module

public import HTProof.Universal.DefectTop

/-!
# Scalar tests for marked diagrams

Section 7, U8(d). The tangential trace can be taken before taking
the radial limit. The scalar test retains compact support at the same
vertex, even when this vertex lies off the defect.
-/

@[expose] public section
noncomputable section
namespace HTProof.Graph.Defect
open Grassmann GraphDir MeasureTheory Filter Topology
open scoped Classical
variable {n m h t r s k : ℕ} {D : Finset (Fin n)} {G : Graph n m} {v : Fin n}

namespace Probe
variable (a : Probe n h t r s)

def scalar (x : Positions n (h+r) (t+s)) := scalarTrace n h t r s (a.a x)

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

def scalarize (v : Fin n) : Probe n h t r s where
  a x := a.scalar x • rootVolume v h t r s
  test := by
    obtain ⟨w,K,hK,hw⟩ := a.test.2.2
    exact scalar_test a.scalar ⟨a.bounded.1,by simpa using a.bounded.2⟩ w hK
      (fun x hx => by simp [scalar,hw x hx]) _

end Probe

variable (u : Fin k → Fin m × Fin (h+r))

theorem flow_scalar (hv : v ∈ D) (ht : tau D G Finset.univ h t r s = 0)
    (a : Probe n h t r s) (e : Fin m) {τ : Times m} (hp : ∀ i, 0 < τ i) :
    flow D G u a.a e τ = flow D G u (a.scalarize v).a e τ := by
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [field_trace _ _ _ hp,field_trace _ _ _ hp,
    trace_scalar (p := ambient D (z,τ)) hv ht e hp (a.a _)]
  simp only [Probe.scalarize,Probe.scalar,map_smul,smul_eq_mul]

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

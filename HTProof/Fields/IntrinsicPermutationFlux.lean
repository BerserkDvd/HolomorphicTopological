module

public import HTProof.Fields.IntrinsicPermutationCurrent

/-!
# The oriented flux under permutations of the heat parameters

Transport the current through position integration and the radial
boundary integral before passing to the local limit.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul
set_option maxHeartbeats 1000000
variable {n m k h t r s : ℕ}

open MeasureTheory Filter Topology
variable (D : Finset (Fin n)) (B : Graph n m) (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m))
  (he : ∀ i, e i ∈ J' ↔ i ∈ E) (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)

variable (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
  (b : Probe n h t r s)
include he

theorem flow_move (i : Fin m) {τ : Times m} (ht : ∀ j, 0 < τ j) :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      Graph.Defect.Intrinsic.flow D (B.permEdges e.symm) J' q a i τ =
    wickPhase E h t r s *
      Graph.Defect.Intrinsic.flow D B E (Prod.map e.symm id ∘ q) a (e.symm i) (τ ∘ e) := by
  rw [Graph.Defect.Intrinsic.flow,Graph.Defect.Intrinsic.flow,
    ← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z =>
    current_move D B E J' e he (ambient D (z,τ)) ht q a i)

theorem flux_move {L : ℝ} (hL : 0 < L) :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      probeFlux D (B.permEdges e.symm) J' q b L =
    wickPhase E h t r s * probeFlux D B E (Prod.map e.symm id ∘ q) b L := by
  unfold Graph.Defect.Intrinsic.probeFlux
  rw [← rimFlux_mul,← rimFlux_mul]
  conv_rhs => rw [← rim_perm e.symm]
  refine rim_congr hL fun i τ ht => ?_
  rw [mul_left_comm,flow_move D B E J' e he q b.a i ht,mul_left_comm]
  rfl

theorem local_move (hc : 0 < r+s) (hg : B.Connected) (hd : D.Nonempty) (hu : Dᶜ.Nonempty)
    (ha : E ⊆ B.edgeSet D) :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      localValue D (B.permEdges e.symm) J' q b =
    wickPhase E h t r s * localValue D B E (Prod.map e.symm id ∘ q) b := by
  have hj : J' ⊆ (B.permEdges e.symm).edgeSet D := by
    intro i hi
    have hv : e.symm i ∈ E := (he _).mp (by simpa using hi)
    exact (Graph.mem_edgeSet _ _ _).mpr ((Graph.mem_edgeSet B D (e.symm i)).mp (ha hv))
  have h₁ := ((local_marked D (B.permEdges e.symm) J' q (hg.permEdges e.symm)
    hd hu hj hc).2 b).const_mul (suspendedOrder E e h t r s * wickPhase J' h t r s)
  have h₂ := ((local_marked D B E (Prod.map e.symm id ∘ q) hg hd hu ha hc).2 b).const_mul
    (wickPhase E h t r s)
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  exact eventually_nhdsWithin_of_forall fun _ hL => flux_move D B E J' e he q b hL

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

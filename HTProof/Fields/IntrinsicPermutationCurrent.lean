module

public import HTProof.Fields.IntrinsicPermutationKernel

/-!
# The integrand of a graph under a permutation of the edges

Layer F, for statement D8 of `SPEC.md`, section 7. The integrand of a graph with bulk and defect
vertices is the product `source` of the test form, the forms of the edges, their exponential
functions and the factors of the holomorphic derivatives in the shifts of the edges. Let the edges
be renumbered by `e`, also in these derivatives. Then the integrand is obtained from that of the
original graph by the renumbering of the times and of their differentials, up to signs
(`source_move`). The sets `E` and `J'` contain the defect edges before and after the renumbering.

For the boundary terms one needs the coefficient of all differentials except that of one time
(`current`). In the formula for it the sign of `e` cancels with the sign of the permutation of the
differentials of the times (`current_move`). Only the sign `suspendedOrder` and the signs
`wickPhase` of the two graphs are left.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
open Graph Graph.Defect Graph.Defect.Intrinsic Koszul
set_option maxHeartbeats 1000000
variable {n m k h t r s : ℕ}

open Grassmann GraphDir
variable (D : Finset (Fin n)) (B : Graph n m) (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m))
  (he : ∀ i, e i ∈ J' ↔ i ∈ E) (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)

variable (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
include he

/-- The factor of the holomorphic derivatives `q` in the shifts of the edges after a renumbering of
the edges. -/
theorem mult_move :
    Graph.Defect.Intrinsic.mult (B.permEdges e.symm) J' q t s p =
      Graph.Defect.Intrinsic.mult B E (Prod.map e.symm id ∘ q) t s (permTimes e.symm p) := by
  have hi (i) : i ∈ J' ↔ e.symm i ∈ E := by simpa using he (e.symm i)
  have hh : Graph.Defect.Intrinsic.Good J' q ↔
      Graph.Defect.Intrinsic.Good E (Prod.map e.symm id ∘ q) := by
    simp only [Graph.Defect.Intrinsic.Good,hi,Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq]
  rw [Graph.Defect.Intrinsic.mult,Graph.Defect.Intrinsic.mult,hh]
  split
  · exact B.lift.zFactor_permEdges e.symm q p.1 p.2
  · rfl

include hp

/-- The integrand without the test form after a renumbering of the edges, up to the signs
`orientedChange` and `wickPhase`. -/
theorem kernel_move :
    orientedChange E J' e h t r s • Graph.Defect.Intrinsic.kernel (B.permEdges e.symm) J' q t s p =
      wickPhase E h t r s • Grassmann.relabel (permDir e.symm)
        (Graph.Defect.Intrinsic.kernel B E (Prod.map e.symm id ∘ q) t s (permTimes e.symm p)) := by
  simp only [Graph.Defect.Intrinsic.kernel,Pi.mul_apply,Form.ofFun,mult_move B E J' e he p,
    weight_move B E J' e he p,map_mul,AlgHom.commutes]
  rw [← mul_smul_comm,blocks_move B E J' e he p hp,← mul_smul_comm]

/-- **The integrand after a renumbering of the edges**, up to the signs `orientedChange` and
`wickPhase`. -/
theorem source_move :
    orientedChange E J' e h t r s • Graph.Defect.Intrinsic.source (B.permEdges e.symm) J' q a p =
      wickPhase E h t r s • Grassmann.relabel (permDir e.symm)
        (Graph.Defect.Intrinsic.source B E (Prod.map e.symm id ∘ q) a (permTimes e.symm p)) := by
  rw [Graph.Defect.Intrinsic.source,Graph.Defect.Intrinsic.source,← mul_smul_comm,
    kernel_move B E J' e he p hp,map_mul,relabel_permDir_posEmbed,← mul_smul_comm]
  rfl

/-- **The coefficient of all differentials except that of the time of the edge `i`**, after a
renumbering of the edges, up to the signs `suspendedOrder` and `wickPhase`. -/
theorem current_move (i : Fin m) :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      (Graph.Defect.current D m h t r s (time i)
        (Graph.Defect.Intrinsic.source (B.permEdges e.symm) J' q a p)) =
    wickPhase E h t r s * Graph.Defect.current D m h t r s (time (e.symm i))
      (Graph.Defect.Intrinsic.source B E (Prod.map e.symm id ∘ q) a (permTimes e.symm p)) := by
  have h₀ : permSign e 1 ≠ 0 := left_ne_zero_of_mul
    (show permSign e 1 * permSign e 1 ≠ 0 by rw [permSign_sq]; exact one_ne_zero)
  apply mul_left_cancel₀ h₀
  rw [← mul_assoc,show permSign e 1 * (suspendedOrder E e h t r s * wickPhase J' h t r s) =
    orientedChange E J' e h t r s by unfold orientedChange; ring,← smul_eq_mul,← map_smul,
    source_move B E J' e he p hp,map_smul]
  simp only [Graph.Defect.current,LinearMap.comp_apply,LinearMap.mulLeft_apply,smul_eq_mul]
  rw [← theta_edges e.symm i,← map_mul,top_perm]
  simp only [permSign,show e.symm = e⁻¹ from rfl,Equiv.Perm.sign_inv,pow_one]
  ring

end HTProof.Pairing.Defect.Intrinsic.Momentum
end

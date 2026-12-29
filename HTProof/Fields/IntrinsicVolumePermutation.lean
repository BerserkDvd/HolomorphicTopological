module

public import HTProof.Fields.IntrinsicPermutationDescent
public import HTProof.Universal.IntrinsicVolumeVertex

/-!
# The amplitude of a graph under a permutation of the edges

Layer F, for statement D8 of `SPEC.md`, section 7. The amplitude `graphValue` of a graph with bulk
and defect vertices at the scale `L` is the integral of its integrand `source` over the positions
and then over the times in `(0, L]`. If the edges are renumbered by `e`, together with the
derivatives in their shifts, it changes by the sign `suspendedOrder` and by the signs `wickPhase` of
the two graphs (`volume_move`). So the amplitude times the sign `sign` of the graph changes by the
sign `suspendedOrder` (`oriented_volume`). For the boundary terms the same is proved in
`IntrinsicPermutationDescent.lean`.
-/

@[expose] public section
noncomputable section
namespace HTProof.Pairing.Defect.Intrinsic.Momentum
open scoped Classical
set_option maxHeartbeats 750000

open Graph Graph.Defect Graph.Defect.Intrinsic Koszul MeasureTheory
variable {n m k h t r s : ℕ}
open Grassmann GraphDir
variable (D : Finset (Fin n)) (B : Graph n m) (E J' : Finset (Fin m)) (e : Equiv.Perm (Fin m))
  (he : ∀ i, e i ∈ J' ↔ i ∈ E) (p : X n m h t r s) (hp : ∀ i, 0 < p.2 i)

variable (q : Fin k → Fin m × Fin (h+r)) (a : TestForm n (h+r) (t+s))
variable (ha : E ⊆ B.edgeSet D)
include he ha


omit ha in
include hp in
/-- The coefficient of all differentials in the integrand after a renumbering of the edges. -/
theorem top_move :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      (top D m h t r s (Graph.Defect.Intrinsic.source (B.permEdges e.symm) J' q a p)) =
    wickPhase E h t r s * top D m h t r s
      (Graph.Defect.Intrinsic.source B E (Prod.map e.symm id ∘ q) a (permTimes e.symm p)) := by
  have h₀ : permSign e 1 ≠ 0 := left_ne_zero_of_mul
    (show permSign e 1 * permSign e 1 ≠ 0 by rw [permSign_sq]; exact one_ne_zero)
  apply mul_left_cancel₀ h₀
  rw [← mul_assoc,show permSign e 1 * (suspendedOrder E e h t r s * wickPhase J' h t r s) =
    orientedChange E J' e h t r s by unfold orientedChange; ring,← smul_eq_mul,← map_smul,
    source_move B E J' e he p hp,map_smul]
  rw [smul_eq_mul,top_perm]
  simp only [permSign,show e.symm = e⁻¹ from rfl,Equiv.Perm.sign_inv,pow_one]
  ring

/-- The integral over the positions at fixed times after a renumbering of the edges. -/
theorem fibre_move {τ : Times m} (ht : ∀ j, 0 < τ j) :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      Graph.Defect.Intrinsic.positionFibre D (B.permEdges e.symm) J' q a τ =
    wickPhase E h t r s *
      Graph.Defect.Intrinsic.positionFibre D B E (Prod.map e.symm id ∘ q) a (τ ∘ e) := by
  have hj : J' ⊆ (B.permEdges e.symm).edgeSet D := by
    intro i hi
    have hv : e.symm i ∈ E := (he _).mp (by simpa using hi)
    exact (Graph.mem_edgeSet _ _ _).mpr ((Graph.mem_edgeSet B D (e.symm i)).mp (ha hv))
  rw [Graph.Defect.Intrinsic.positionFibre,Graph.Defect.Intrinsic.positionFibre,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [position_top _ _ _ hj ht,position_top _ _ _ ha (τ := τ ∘ e) (fun i => ht (e i))]
  exact top_move D B E J' e he (ambient D (x,τ)) ht q a

/-- **The amplitude at the scale `L` after a renumbering of the edges.** -/
theorem volume_move (L : ℝ) :
    (suspendedOrder E e h t r s * wickPhase J' h t r s) *
      Graph.Defect.Intrinsic.graphValue D (B.permEdges e.symm) J' q a L =
    wickPhase E h t r s *
      Graph.Defect.Intrinsic.graphValue D B E (Prod.map e.symm id ∘ q) a L := by
  have heq := he
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e.symm
  have he (τ : Fin m → ℝ) : φ τ = τ ∘ e := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) τ (e j)
    rwa [Equiv.symm_apply_apply] at h
  have hp : φ ⁻¹' cube m L = cube m L := by
    ext τ
    simp only [Set.mem_preimage,he,cube,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · exact fun h i => h (e i)
  have hm : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) e.symm
  have hi := hm.setIntegral_preimage_emb φ.measurableEmbedding
    (Graph.Defect.Intrinsic.positionFibre D B E (Prod.map e.symm id ∘ q) a) (cube m L)
  rw [hp] at hi
  rw [Graph.Defect.Intrinsic.graphValue,Graph.Defect.Intrinsic.graphValue]
  erw [← hi,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun (BoxTrace.measurableSet_region _ _) fun τ ht => ?_
  rw [he]
  exact fibre_move D B E J' e heq q a ha (fun i => (ht i (Set.mem_univ _)).1)

/-- **The amplitude with the sign of the graph** after a renumbering `e` of the edges. It changes by
the sign `suspendedOrder`. The set `J'` contains the defect edges after the renumbering, and `face`
is `0` or `1` in the applications. -/
theorem oriented_volume (L : ℝ) (face : ℕ) :
    (suspendedOrder E e h t r s * sign D J' face h t r s) *
      Graph.Defect.Intrinsic.graphValue D (B.permEdges e.symm) J' (Prod.map e id ∘ q) a L =
    sign D E face h t r s * Graph.Defect.Intrinsic.graphValue D B E q a L := by
  have hj : J'ᶜ.card = Eᶜ.card := by
    rw [← Finset.card_map (f := e.toEmbedding) (s := Eᶜ)]
    congr 1
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [he]
  have hh : bulkPhase D J' h t r s = bulkPhase D E h t r s := by simp only [bulkPhase,hj]
  have hi : countPhase D J' face h t r s = countPhase D E face h t r s := by
    simp only [countPhase,hj]
  have ht := volume_move D B E J' e he (Prod.map e id ∘ q) a ha L
  have hq : Prod.map e.symm id ∘ (Prod.map e id ∘ q) = q := by
    funext i
    apply Prod.ext <;> simp
  rw [hq] at ht
  rw [sign,sign,hh,hi]
  linear_combination (bulkPhase D E h t r s * countPhase D E face h t r s) * ht


end HTProof.Pairing.Defect.Intrinsic.Momentum
end
